use std::{
    collections::VecDeque,
    fs::{File, OpenOptions},
    os::fd::AsRawFd,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering},
        mpsc::Sender,
        Arc,
    },
};

use io_uring::{opcode, types, IoUring};
use log::warn;
use nix::fcntl::{fallocate, FallocateFlags};

use super::{BgWorkerRequest, BlockDevice, IoChannel, SharedBuffer};
use crate::{backends::SECTOR_SIZE, config::v2::tuning::IoEngine, Result, ResultExt};

const UNKNOWN: u8 = 0;
const PENDING: u8 = 1;
const ALLOCATED: u8 = 2;

struct AllocationState {
    regions: Vec<AtomicU8>,
    granularity: u64,
    disk_size: u64,
    outstanding: AtomicUsize,
    limit: usize,
    enabled: AtomicBool,
    path: PathBuf,
}

impl AllocationState {
    fn new(path: &Path, disk_size: u64, granularity: u64, limit: usize) -> Result<Arc<Self>> {
        let count = usize::try_from(disk_size.div_ceil(granularity)).map_err(|e| {
            crate::ubiblk_error!(InvalidParameter {
                description: format!("Too many preallocation regions: {e}"),
            })
        })?;
        let mut regions = Vec::new();
        regions.try_reserve_exact(count).map_err(|e| {
            crate::ubiblk_error!(InvalidParameter {
                description: format!("Failed to allocate preallocation state: {e}"),
            })
        })?;
        regions.resize_with(count, || AtomicU8::new(UNKNOWN));
        Ok(Arc::new(Self {
            regions,
            granularity,
            disk_size,
            outstanding: AtomicUsize::new(0),
            limit,
            enabled: AtomicBool::new(true),
            path: path.to_path_buf(),
        }))
    }

    fn disable(&self, reason: impl std::fmt::Display) {
        if self.enabled.swap(false, Ordering::AcqRel) {
            warn!(
                "Disabling online preallocation for {} for this run: {reason}; normal I/O continues",
                self.path.display()
            );
        }
    }

    fn request(&self, region_id: usize, sender: &Sender<BgWorkerRequest>) {
        if !self.enabled.load(Ordering::Acquire)
            || self.regions[region_id]
                .compare_exchange(UNKNOWN, PENDING, Ordering::AcqRel, Ordering::Acquire)
                .is_err()
        {
            return;
        }
        if self
            .outstanding
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |count| {
                (count < self.limit).then_some(count + 1)
            })
            .is_err()
        {
            self.regions[region_id].store(UNKNOWN, Ordering::Release);
            return;
        }
        if let Err(e) = sender.send(BgWorkerRequest::Preallocate { region_id }) {
            self.disable(format_args!("Failed to enqueue region {region_id}: {e}"));
            self.finish(region_id, false);
        }
    }

    fn range(&self, region_id: usize) -> (u64, u64) {
        // IDs originate from a bounds-checked write and the validated state size.
        let offset = region_id as u64 * self.granularity;
        (offset, self.granularity.min(self.disk_size - offset))
    }

    fn finish(&self, region_id: usize, success: bool) {
        self.regions[region_id].store(
            if success { ALLOCATED } else { UNKNOWN },
            Ordering::Release,
        );
        self.outstanding.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Built before starting the worker, so the validated file stays open.
pub(crate) struct PreallocConfig {
    file: File,
    state: Arc<AllocationState>,
    engine: IoEngine,
}

impl PreallocConfig {
    pub(crate) fn new(
        path: &Path,
        disk_size: u64,
        sector_size: usize,
        granularity: u64,
        limit: usize,
        engine: IoEngine,
    ) -> Result<Self> {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .with_context(|| format!("Failed to open preallocation target {}", path.display()))?;
        let metadata = file.metadata().context("Failed to stat preallocation target")?;
        let fs = nix::sys::statfs::fstatfs(&file).map_err(|e| {
            crate::ubiblk_error!(InvalidParameter {
                description: format!("Failed to stat preallocation filesystem: {e}"),
            })
        })?;
        if !metadata.is_file()
            || metadata.len() != disk_size
            || disk_size > i64::MAX as u64
            || granularity == 0
            || !granularity.is_power_of_two()
            || granularity > i64::MAX as u64
            || !granularity.is_multiple_of(fs.block_size() as u64)
            || !granularity.is_multiple_of(sector_size as u64)
            || limit == 0
        {
            return Err(crate::ubiblk_error!(InvalidParameter {
                description: format!(
                    "online_preallocation_granularity requires a regular data file with a \
                     representable size, a positive queue size, and a power-of-two granularity \
                     aligned to filesystem blocks and logical sectors: {}",
                    path.display()
                ),
            }));
        }
        Ok(Self {
            file,
            state: AllocationState::new(path, disk_size, granularity, limit)?,
            engine,
        })
    }

    pub(crate) fn wrap(
        &self,
        base: Box<dyn BlockDevice>,
        sender: Sender<BgWorkerRequest>,
    ) -> Box<dyn BlockDevice> {
        Box::new(PreallocBlockDevice {
            base,
            state: self.state.clone(),
            sender,
        })
    }
}

struct PreallocBlockDevice {
    base: Box<dyn BlockDevice>,
    state: Arc<AllocationState>,
    sender: Sender<BgWorkerRequest>,
}

impl BlockDevice for PreallocBlockDevice {
    fn create_channel(&self) -> Result<Box<dyn IoChannel>> {
        Ok(Box::new(PreallocChannel {
            base: self.base.create_channel()?,
            state: self.state.clone(),
            sender: self.sender.clone(),
            failed: Vec::new(),
        }))
    }

    fn sector_count(&self) -> u64 {
        self.base.sector_count()
    }

    fn logical_sector_size(&self) -> usize {
        self.base.logical_sector_size()
    }

    fn clone(&self) -> Box<dyn BlockDevice> {
        Box::new(Self {
            base: self.base.clone(),
            state: self.state.clone(),
            sender: self.sender.clone(),
        })
    }
}

struct PreallocChannel {
    base: Box<dyn IoChannel>,
    state: Arc<AllocationState>,
    sender: Sender<BgWorkerRequest>,
    failed: Vec<(usize, bool)>,
}

impl IoChannel for PreallocChannel {
    fn add_read(&mut self, offset: u64, count: u32, buf: SharedBuffer, id: usize) {
        self.base.add_read(offset, count, buf, id);
    }

    fn add_write(&mut self, offset: u64, count: u32, buf: SharedBuffer, id: usize) {
        let range = offset.checked_mul(SECTOR_SIZE as u64).and_then(|start| {
            start
                .checked_add(count as u64 * SECTOR_SIZE as u64)
                .filter(|&end| count != 0 && end <= self.state.disk_size)
                .map(|end| (start, end))
        });
        let Some((start, end)) = range else {
            log::error!("Invalid preallocation write range: sector {offset}, count {count}");
            self.failed.push((id, false));
            return;
        };
        if self.state.enabled.load(Ordering::Acquire) {
            for region in start / self.state.granularity..=(end - 1) / self.state.granularity {
                self.state.request(region as usize, &self.sender);
            }
        }
        self.base.add_write(offset, count, buf, id);
    }

    fn add_flush(&mut self, id: usize) {
        self.base.add_flush(id);
    }

    fn submit(&mut self) -> Result<()> {
        self.base.submit()
    }

    fn poll(&mut self) -> Vec<(usize, bool)> {
        let mut finished = std::mem::take(&mut self.failed);
        finished.extend(self.base.poll());
        finished
    }

    fn busy(&self) -> bool {
        self.base.busy() || !self.failed.is_empty()
    }
}

pub(crate) struct PreallocTask {
    file: File,
    state: Arc<AllocationState>,
    ring: Option<IoUring>,
    queued: VecDeque<usize>,
    in_flight: Option<usize>,
}

impl PreallocTask {
    pub(crate) fn new(config: PreallocConfig) -> Result<Self> {
        let ring = match config.engine {
            IoEngine::IoUring => {
                Some(IoUring::new(2).context("Failed to create preallocation io_uring")?)
            }
            IoEngine::Sync => None,
        };
        Ok(Self {
            file: config.file,
            state: config.state,
            ring,
            queued: VecDeque::new(),
            in_flight: None,
        })
    }

    pub(crate) fn enqueue(&mut self, region_id: usize) {
        self.queued.push_back(region_id);
    }

    fn complete(&mut self, region_id: usize, result: std::io::Result<()>) {
        if let Err(e) = &result {
            let (offset, length) = self.state.range(region_id);
            self.state
                .disable(format_args!("fallocate at {offset}, length {length}: {e}"));
        }
        self.state.finish(region_id, result.is_ok());
    }

    pub(crate) fn update(&mut self) {
        let completion = self
            .ring
            .as_mut()
            .and_then(|ring| ring.completion().next())
            .map(|entry| entry.result());
        if let Some(result) = completion {
            let region_id = self.in_flight.take().expect("allocation is in flight");
            self.complete(
                region_id,
                if result == 0 {
                    Ok(())
                } else {
                    Err(std::io::Error::from_raw_os_error(-result))
                },
            );
        }
        if !self.state.enabled.load(Ordering::Acquire) {
            for region_id in self.queued.drain(..) {
                self.state.finish(region_id, false);
            }
            return;
        }
        if self.in_flight.is_some() {
            return;
        }
        let Some(region_id) = self.queued.pop_front() else {
            return;
        };
        let (offset, length) = self.state.range(region_id);
        if let Some(ring) = &mut self.ring {
            let entry = opcode::Fallocate::new(types::Fd(self.file.as_raw_fd()), length)
                .offset(offset)
                .mode(libc::FALLOC_FL_KEEP_SIZE)
                .build();
            // This task has at most one request in flight and owns the file.
            unsafe { ring.submission().push(&entry) }.expect("single allocation fits in ring");
            self.in_flight = Some(region_id);
            if let Err(e) = ring.submit() {
                // Dropping the ring cancels/waits for any request the kernel accepted.
                self.ring = None;
                self.in_flight = None;
                self.complete(region_id, Err(e));
            }
        } else {
            let result = fallocate(
                &self.file,
                FallocateFlags::FALLOC_FL_KEEP_SIZE,
                offset as i64,
                length as i64,
            )
            .map_err(std::io::Error::from);
            self.complete(region_id, result);
        }
    }

    pub(crate) fn busy(&self) -> bool {
        self.in_flight.is_some() || !self.queued.is_empty()
    }
}

impl Drop for PreallocTask {
    fn drop(&mut self) {
        self.state.enabled.store(false, Ordering::Release);
        // Tear down the ring while the allocation descriptor is still alive.
        self.ring.take();
        if let Some(region_id) = self.in_flight.take() {
            self.state.finish(region_id, false);
        }
        for region_id in self.queued.drain(..) {
            self.state.finish(region_id, false);
        }
    }
}
