use super::{BlockDevice, IoChannel, SharedBuffer};
use crate::{backends::SECTOR_SIZE, Result, ResultExt};
use io_uring::IoUring;
use log::error;
use nix::errno::Errno;
use std::{
    collections::HashMap,
    fs::{File, OpenOptions},
    os::fd::AsRawFd,
    os::unix::fs::OpenOptionsExt,
    path::PathBuf,
};

struct UringIoChannel {
    file: File,
    ring: IoUring,
    pending: u64,
    submissions: u64,
    completions: u64,
    finished_requests: Vec<(usize, bool)>,
    expected_bytes: HashMap<u64, u32>,
    sync_io: bool,
}

impl UringIoChannel {
    fn new(
        path: &str,
        queue_size: usize,
        readonly: bool,
        direct_io: bool,
        sync_io: bool,
    ) -> Result<Self> {
        let mut opts = OpenOptions::new();
        opts.read(true).write(!readonly);
        let mut flags = 0;
        if direct_io {
            flags |= libc::O_DIRECT;
        }
        if sync_io {
            flags |= libc::O_SYNC;
        }
        if flags != 0 {
            opts.custom_flags(flags);
        }
        let file = opts
            .open(path)
            .with_context(|| format!("Failed to open file {path}"))?;
        let io_uring_entries: u32 = queue_size.try_into().map_err(|_| {
            error!("Invalid queue size: {queue_size}");
            crate::ubiblk_error!(InvalidParameter {
                description: "Invalid io_uring queue size".to_string(),
            })
        })?;
        let ring = IoUring::new(io_uring_entries).context("Failed to create io_uring instance")?;
        Ok(UringIoChannel {
            file,
            ring,
            pending: 0,
            submissions: 0,
            completions: 0,
            finished_requests: Vec::new(),
            expected_bytes: HashMap::new(),
            sync_io,
        })
    }
}

// In-flight buffer contract: `add_read`/`add_write` hand the kernel a raw
// pointer into `buf` and then drop the `AtomicRefCell` guard, but the kernel
// keeps reading/writing that memory until the matching completion is reaped in
// `poll`. Nothing may borrow or move the buffer between submission and its CQE;
// the borrow system cannot see the kernel's outstanding access. Safety
// therefore rests on the caller's request-slot lifecycle (a slot is not reused
// until its completion), not on `AtomicRefCell`; the `Send`/`Sync` on
// `SharedBuffer` does not make concurrent access during this window sound.
impl UringIoChannel {
    /// SQEs that io_uring_enter did not consume stay in the ring, counted as
    /// pending, until a later call enters them.
    fn enter(&mut self) -> std::io::Result<()> {
        if self.pending == 0 {
            return Ok(());
        }
        let submitted = self.ring.submit()? as u64;
        self.submissions += submitted;
        self.pending -= submitted;
        Ok(())
    }
}

impl IoChannel for UringIoChannel {
    fn add_read(&mut self, sector_offset: u64, sector_count: u32, buf: SharedBuffer, id: usize) {
        let mut buf = buf.borrow_mut();
        let fd = self.file.as_raw_fd();
        let len = sector_count * SECTOR_SIZE as u32;
        let read_e = io_uring::opcode::Read::new(io_uring::types::Fd(fd), buf.as_mut_ptr(), len)
            .offset(sector_offset * SECTOR_SIZE as u64)
            .build()
            .user_data(id as u64);
        let push_result = unsafe { self.ring.submission().push(&read_e) };
        if push_result.is_err() {
            self.finished_requests.push((id, false));
            return;
        }
        self.expected_bytes.insert(id as u64, len);
        self.pending += 1;
    }

    fn add_write(&mut self, sector_offset: u64, sector_count: u32, buf: SharedBuffer, id: usize) {
        let buf = buf.borrow();
        let fd = self.file.as_raw_fd();
        let len = sector_count * SECTOR_SIZE as u32;
        let write_e = io_uring::opcode::Write::new(io_uring::types::Fd(fd), buf.as_ptr(), len)
            .offset(sector_offset * SECTOR_SIZE as u64)
            .build()
            .user_data(id as u64);
        let push_result = unsafe { self.ring.submission().push(&write_e) };
        if push_result.is_err() {
            self.finished_requests.push((id, false));
            return;
        }
        self.expected_bytes.insert(id as u64, len);
        self.pending += 1;
    }

    fn add_flush(&mut self, id: usize) {
        if self.sync_io {
            self.finished_requests.push((id, true));
            return;
        }
        let fd = self.file.as_raw_fd();
        let flush_e = io_uring::opcode::Fsync::new(io_uring::types::Fd(fd))
            .build()
            .user_data(id as u64);
        let push_result = unsafe { self.ring.submission().push(&flush_e) };
        if push_result.is_err() {
            self.finished_requests.push((id, false));
            return;
        }
        self.expected_bytes.insert(id as u64, 0);
        self.pending += 1;
    }

    fn submit(&mut self) {
        if let Err(e) = self.enter() {
            error!("Failed to submit IO requests, will retry: {e}");
        }
    }

    fn poll(&mut self) -> Vec<(usize, bool)> {
        let mut finished_requests = std::mem::take(&mut self.finished_requests);
        loop {
            let maybe_entry = { self.ring.completion().next() };
            match maybe_entry {
                Some(entry) => {
                    let result = entry.result();
                    let id = entry.user_data();
                    let expected = self.expected_bytes.remove(&id);
                    let success = if result < 0 {
                        error!("IO request failed: {}", Errno::from_raw(-result));
                        false
                    } else {
                        match expected {
                            Some(expected) if result as u32 == expected => true,
                            Some(expected) => {
                                error!(
                                    "IO request transferred {result} bytes, expected {expected}"
                                );
                                false
                            }
                            None => {
                                error!("Completion for request {id}, which is not in flight");
                                false
                            }
                        }
                    };
                    finished_requests.push((id as usize, success));
                    self.completions += 1;
                }
                None => break,
            }
        }
        let _ = self.enter();
        finished_requests
    }

    fn busy(&self) -> bool {
        self.submissions > self.completions
            || !self.finished_requests.is_empty()
            || self.pending > 0
    }
}

pub struct UringBlockDevice {
    path: PathBuf,
    sector_count: u64,
    logical_sector_size: usize,
    queue_size: usize,
    readonly: bool,
    direct_io: bool,
    sync: bool,
}

impl BlockDevice for UringBlockDevice {
    fn create_channel(&self) -> Result<Box<dyn IoChannel>> {
        let channel = UringIoChannel::new(
            self.path.to_string_lossy().as_ref(),
            self.queue_size,
            self.readonly,
            self.direct_io,
            self.sync,
        )?;
        Ok(Box::new(channel))
    }

    fn sector_count(&self) -> u64 {
        self.sector_count
    }

    fn logical_sector_size(&self) -> usize {
        self.logical_sector_size
    }

    fn clone(&self) -> Box<dyn BlockDevice> {
        Box::new(UringBlockDevice {
            path: self.path.clone(),
            sector_count: self.sector_count,
            logical_sector_size: self.logical_sector_size,
            queue_size: self.queue_size,
            readonly: self.readonly,
            direct_io: self.direct_io,
            sync: self.sync,
        })
    }
}

impl UringBlockDevice {
    pub fn new(
        path: PathBuf,
        queue_size: usize,
        readonly: bool,
        direct_io: bool,
        sync: bool,
    ) -> Result<Box<Self>> {
        if !queue_size.is_power_of_two() {
            error!("Invalid queue size: {queue_size}");
            return Err(crate::ubiblk_error!(InvalidParameter {
                description: "queue_size must be a positive power of two".to_string(),
            }));
        }
        match std::fs::metadata(&path) {
            Ok(metadata) => {
                let size = super::detect_size(&path, &metadata)?;
                // Only direct I/O is bound to the sector size of the disk. A
                // device shown to a guest reports it anyway; see
                // `with_disk_sector_size`.
                let logical_sector_size = super::checked_sector_size(&path, size, direct_io)?;
                let sector_count = size / SECTOR_SIZE as u64;
                Ok(Box::new(UringBlockDevice {
                    path,
                    sector_count,
                    logical_sector_size,
                    queue_size,
                    readonly,
                    direct_io,
                    sync,
                }))
            }
            Err(e) => {
                error!("Failed to get metadata for {}: {}", path.display(), e);
                Err(crate::ubiblk_error!(IoError { source: e }))
            }
        }
    }

    /// Reports the sector size of the disk under the file even without direct
    /// I/O. A guest is shown this size and lays out its partition table in it,
    /// so it must not depend on how the file is opened.
    pub fn with_disk_sector_size(mut self: Box<Self>) -> Result<Box<Self>> {
        if !self.direct_io {
            let size = self.sector_count * SECTOR_SIZE as u64;
            self.logical_sector_size = super::checked_sector_size(&self.path, size, true)?;
        }
        Ok(self)
    }
}

#[cfg(test)]
mod tests {
    use crate::block_device::{shared_buffer, wait_for_completion};
    use crate::UbiblkError;

    use super::*;

    use std::{io::Write, thread::sleep, time::Duration};
    use tempfile::NamedTempFile;

    fn spin_until_complete(chan: &mut Box<dyn IoChannel>) -> Vec<(usize, bool)> {
        let mut completed = vec![];
        while chan.busy() {
            completed.extend(chan.poll());
            sleep(Duration::from_millis(10));
        }
        completed
    }

    // Verify that a channel created from a writable device can perform a
    // complete write followed by a read of the same sector.
    #[test]
    fn create_channel_and_basic_io() -> Result<()> {
        let tmpfile = NamedTempFile::new()?;
        let path = tmpfile.path().to_owned();
        let block_dev = UringBlockDevice::new(path.clone(), 8, false, false, false)?;
        let mut chan = block_dev.create_channel()?;

        // Write sector 0
        let pattern = vec![0xABu8; SECTOR_SIZE];
        let write_buf = shared_buffer(SECTOR_SIZE);
        write_buf
            .borrow_mut()
            .as_mut_slice()
            .copy_from_slice(&pattern);
        chan.add_write(0, 1, write_buf.clone(), 1);
        chan.submit();
        let result = spin_until_complete(&mut chan);
        assert_eq!(result, vec![(1, true)]);

        // Read it back
        let read_buf = shared_buffer(SECTOR_SIZE);
        chan.add_read(0, 1, read_buf.clone(), 2);
        chan.submit();
        let result = spin_until_complete(&mut chan);
        assert_eq!(result, vec![(2, true)]);
        assert_eq!(read_buf.borrow().as_slice(), pattern.as_slice());

        Ok(())
    }

    // When the block device is opened read only, read requests succeed while
    // writes are rejected.
    #[test]
    fn create_channel_and_basic_io_readonly() -> Result<()> {
        let mut tmpfile = NamedTempFile::new()?;
        tmpfile.as_file_mut().set_len(SECTOR_SIZE as u64)?;
        let path = tmpfile.path().to_owned();
        let block_dev = UringBlockDevice::new(path.clone(), 8, true, false, false)?;
        let mut chan = block_dev.create_channel()?;

        // Read sector 0
        let read_buf = shared_buffer(SECTOR_SIZE);
        chan.add_read(0, 1, read_buf.clone(), 2);
        chan.submit();
        let result = spin_until_complete(&mut chan);
        assert_eq!(result, vec![(2, true)]);

        // Attempt to write should fail
        let write_buf = shared_buffer(SECTOR_SIZE);
        write_buf.borrow_mut().as_mut_slice().fill(0xABu8);
        chan.add_write(0, 1, write_buf.clone(), 1);
        chan.submit();
        let result = spin_until_complete(&mut chan);
        assert_eq!(result, vec![(1, false)]);

        Ok(())
    }

    // A read that runs off the end of a file comes back short, not failed.
    #[test]
    fn a_short_read_fails() -> Result<()> {
        let mut tmpfile = NamedTempFile::new()?;
        let pattern = vec![0xA5u8; SECTOR_SIZE];
        tmpfile.as_file_mut().write_all(&pattern)?;
        let block_dev = UringBlockDevice::new(tmpfile.path().to_owned(), 8, true, false, false)?;
        let mut chan = block_dev.create_channel()?;

        let buf = shared_buffer(2 * SECTOR_SIZE);
        chan.add_read(0, 2, buf.clone(), 1);
        chan.submit();

        assert_eq!(spin_until_complete(&mut chan), vec![(1, false)]);
        // It failed for being short, not for never having run.
        assert_eq!(&buf.borrow().as_slice()[..SECTOR_SIZE], pattern.as_slice());
        Ok(())
    }

    // Moved past the end, it comes back as a transfer of zero bytes.
    #[test]
    fn a_read_past_the_end_of_the_file_fails() -> Result<()> {
        let mut tmpfile = NamedTempFile::new()?;
        tmpfile.as_file_mut().set_len(SECTOR_SIZE as u64)?;
        let block_dev = UringBlockDevice::new(tmpfile.path().to_owned(), 8, true, false, false)?;
        let mut chan = block_dev.create_channel()?;

        let buf = shared_buffer(SECTOR_SIZE);
        chan.add_read(4, 1, buf.clone(), 1);
        chan.submit();

        assert_eq!(spin_until_complete(&mut chan), vec![(1, false)]);
        Ok(())
    }

    // Creating a device backed by a file whose size is not a multiple of the
    // sector size should fail.
    #[test]
    fn new_with_unaligned_size_fails() -> Result<()> {
        let mut tmpfile = NamedTempFile::new()?;
        tmpfile.as_file_mut().set_len(SECTOR_SIZE as u64 + 1)?;
        let path = tmpfile.path().to_owned();
        let result = UringBlockDevice::new(path, 8, false, false, false);
        assert!(result.is_err());
        Ok(())
    }

    // Creating a device with a path that does not exist should return an error.
    #[test]
    fn new_invalid_path_fails() -> Result<()> {
        let mut path = std::env::temp_dir();
        path.push("ubiblk_nonexistent_file");
        let result = UringBlockDevice::new(path, 8, false, false, false);
        assert!(result.is_err());
        Ok(())
    }

    // Providing a queue size that is not a positive power of two should fail.
    #[test]
    fn new_invalid_queue_size_fails() -> Result<()> {
        let tmpfile = NamedTempFile::new()?;
        let path = tmpfile.path().to_owned();
        let result = UringBlockDevice::new(path, 3, false, false, false);
        assert!(matches!(result, Err(UbiblkError::InvalidParameter { .. })));
        Ok(())
    }

    // Queue size zero should also be rejected.
    #[test]
    fn new_zero_queue_size_fails() -> Result<()> {
        let tmpfile = NamedTempFile::new()?;
        let path = tmpfile.path().to_owned();
        let result = UringBlockDevice::new(path, 0, false, false, false);
        assert!(matches!(result, Err(UbiblkError::InvalidParameter { .. })));
        Ok(())
    }

    // Verify that `busy` reports queued IO and that a flush request is handled.
    #[test]
    fn busy_and_flush() -> Result<()> {
        let tmpfile = NamedTempFile::new()?;
        let path = tmpfile.path().to_owned();
        let block_dev = UringBlockDevice::new(path.clone(), 8, false, false, false)?;
        let mut chan = block_dev.create_channel()?;

        // Queue a write followed by a flush and ensure busy() reflects it.
        let write_buf = shared_buffer(SECTOR_SIZE);
        write_buf.borrow_mut().as_mut_slice().fill(0xCDu8);
        chan.add_write(0, 1, write_buf.clone(), 1);
        chan.add_flush(2);
        assert!(chan.busy());
        chan.submit();
        assert!(chan.busy());
        let result = spin_until_complete(&mut chan);
        assert_eq!(result.len(), 2);
        assert!(!chan.busy());
        Ok(())
    }

    // When opened with O_SYNC, flush requests should complete without issuing
    // an fsync operation.
    #[test]
    fn sync_flush_noop() -> Result<()> {
        let tmpfile = NamedTempFile::new()?;
        let path = tmpfile.path().to_owned();
        let block_dev = UringBlockDevice::new(path.clone(), 8, false, false, true)?;
        let mut chan = block_dev.create_channel()?;

        chan.add_flush(1);
        assert!(chan.busy());
        chan.submit();
        let result = spin_until_complete(&mut chan);
        assert_eq!(result, vec![(1, true)]);
        Ok(())
    }

    // When the submission queue is full, additional requests are rejected and
    // reported as failed.
    #[test]
    fn queue_overflow() -> Result<()> {
        let tmpfile = NamedTempFile::new()?;
        let path = tmpfile.path().to_owned();
        // Queue size of one allows only a single in-flight request.
        let block_dev = UringBlockDevice::new(path.clone(), 1, false, false, false)?;
        let mut chan = block_dev.create_channel()?;

        let write_buf1 = shared_buffer(SECTOR_SIZE);
        write_buf1.borrow_mut().as_mut_slice().fill(0xAAu8);
        chan.add_write(0, 1, write_buf1.clone(), 1);
        // Second request should fail to queue.
        let write_buf2 = shared_buffer(SECTOR_SIZE);
        write_buf2.borrow_mut().as_mut_slice().fill(0xBBu8);
        chan.add_write(1, 1, write_buf2.clone(), 2);
        chan.submit();
        let result = spin_until_complete(&mut chan);
        assert!(result.contains(&(1, true)));
        assert!(result.contains(&(2, false)));
        Ok(())
    }

    // When there are failed submissions that haven't been reported yet, busy()
    // should still return true so the caller knows to poll for them.
    #[test]
    fn busy_reports_finished_requests() -> Result<()> {
        let tmpfile = NamedTempFile::new()?;
        let path = tmpfile.path().to_owned();
        let mut chan = UringIoChannel::new(path.to_str().unwrap(), 8, false, false, false)?;

        assert!(!chan.busy());

        chan.finished_requests.push((1, false));
        assert!(chan.busy());

        let result = chan.poll();
        assert_eq!(result, vec![(1, false)]);
        assert!(!chan.busy());
        Ok(())
    }

    // Verify that direct I/O works for basic read and write operations.
    #[test]
    fn direct_io_basic_io() -> Result<()> {
        let tmpfile = NamedTempFile::new()?;
        let path = tmpfile.path().to_owned();
        let block_dev = UringBlockDevice::new(path.clone(), 8, false, true, false)?;
        let sectors = (block_dev.logical_sector_size() / SECTOR_SIZE) as u32;
        let mut chan = block_dev.create_channel()?;

        let pattern = vec![0xACu8; sectors as usize * SECTOR_SIZE];
        let write_buf = shared_buffer(sectors as usize * SECTOR_SIZE);
        write_buf
            .borrow_mut()
            .as_mut_slice()
            .copy_from_slice(&pattern);
        chan.add_write(0, sectors, write_buf.clone(), 1);
        chan.submit();
        let result = spin_until_complete(&mut chan);
        assert_eq!(result, vec![(1, true)]);

        let read_buf = shared_buffer(sectors as usize * SECTOR_SIZE);
        chan.add_read(0, sectors, read_buf.clone(), 2);
        chan.submit();
        let result = spin_until_complete(&mut chan);
        assert_eq!(result, vec![(2, true)]);
        assert_eq!(read_buf.borrow().as_slice(), pattern.as_slice());

        Ok(())
    }

    // Ensure queue overflow handling also works when direct I/O is enabled.
    #[test]
    fn direct_io_queue_overflow() -> Result<()> {
        let tmpfile = NamedTempFile::new()?;
        let path = tmpfile.path().to_owned();
        let block_dev = UringBlockDevice::new(path.clone(), 1, false, true, false)?;
        let sectors = (block_dev.logical_sector_size() / SECTOR_SIZE) as u32;
        let mut chan = block_dev.create_channel()?;

        let write_buf1 = shared_buffer(sectors as usize * SECTOR_SIZE);
        write_buf1.borrow_mut().as_mut_slice().fill(0xAAu8);
        chan.add_write(0, sectors, write_buf1.clone(), 1);

        let write_buf2 = shared_buffer(sectors as usize * SECTOR_SIZE);
        write_buf2.borrow_mut().as_mut_slice().fill(0xBBu8);
        chan.add_write(sectors as u64, sectors, write_buf2.clone(), 2);
        chan.submit();
        let result = spin_until_complete(&mut chan);
        assert!(result.contains(&(1, true)));
        assert!(result.contains(&(2, false)));
        Ok(())
    }

    #[test]
    fn test_clone() -> Result<()> {
        let tmpfile = NamedTempFile::new()?;
        let path = tmpfile.path().to_path_buf();
        let device = UringBlockDevice::new(path, 8, false, true, true)?;
        let sectors = (device.logical_sector_size() / SECTOR_SIZE) as u32;
        let device_clone = device.clone();
        assert_eq!(device.sector_count(), device_clone.sector_count());

        // Write to the clone & read from the original to verify they access the
        // same file.
        let mut chan_clone = device_clone.create_channel()?;
        let pattern = vec![0xDEu8; sectors as usize * SECTOR_SIZE];
        let write_buf = shared_buffer(sectors as usize * SECTOR_SIZE);
        write_buf
            .borrow_mut()
            .as_mut_slice()
            .copy_from_slice(&pattern);
        chan_clone.add_write(0, sectors, write_buf.clone(), 1);
        chan_clone.submit();
        wait_for_completion(chan_clone.as_mut(), 1, Duration::from_secs(5))?;
        chan_clone.add_flush(0);
        chan_clone.submit();
        wait_for_completion(chan_clone.as_mut(), 0, Duration::from_secs(5))?;
        let mut chan = device.create_channel()?;
        let read_buf = shared_buffer(sectors as usize * SECTOR_SIZE);
        chan.add_read(0, sectors, read_buf.clone(), 2);
        chan.submit();
        wait_for_completion(chan.as_mut(), 2, Duration::from_secs(5))?;
        assert_eq!(read_buf.borrow().as_slice(), pattern.as_slice());
        Ok(())
    }

    #[test]
    fn test_channel_errors_if_file_is_missing() {
        let path = PathBuf::from("/nonexistent/file/for/testing");
        let result = UringIoChannel::new(path.to_str().unwrap(), 8, false, false, false);
        assert!(matches!(result, Err(crate::UbiblkError::IoError { .. })));
    }

    #[test]
    fn test_channel_errors_if_queue_size_too_large() {
        let tmpfile = NamedTempFile::new().unwrap();
        let path = tmpfile.path().to_owned();
        let queue_size: usize = 1 << 35; // excessively large
        let result = UringIoChannel::new(path.to_str().unwrap(), queue_size, false, false, false);
        assert!(matches!(
            result,
            Err(crate::UbiblkError::InvalidParameter { .. })
        ));
    }

    #[test]
    fn test_channel_errors_if_io_uring_new_fails() {
        let tmpfile = NamedTempFile::new().unwrap();
        let path = tmpfile.path().to_owned();
        let queue_size: usize = 0; // invalid size to trigger io_uring::IoUring::new failure
        let result = UringIoChannel::new(path.to_str().unwrap(), queue_size, false, false, false);
        assert!(matches!(result, Err(crate::UbiblkError::IoError { .. })));
    }
}
