use crate::utils::aligned_buffer::AlignedBuf;
use crate::Result;
use atomic_refcell::AtomicRefCell;
use std::sync::Arc;

pub type SharedBuffer = Arc<AtomicRefCell<AlignedBuf>>;

pub fn shared_buffer(size: usize) -> SharedBuffer {
    Arc::new(AtomicRefCell::new(AlignedBuf::new(size)))
}

// `Send` lets an `IoChannel` (and the buffers it holds) live on a worker thread
// that the vhost/ublk backends move it onto. Each channel is still only ever
// touched by its owning thread; the bound just lets us express that in the type
// system instead of an `unsafe impl Send` on the backend thread.
pub trait IoChannel: Send {
    fn add_read(&mut self, sector_offset: u64, sector_count: u32, buf: SharedBuffer, id: usize);
    fn add_write(&mut self, sector_offset: u64, sector_count: u32, buf: SharedBuffer, id: usize);
    fn add_flush(&mut self, id: usize);
    /// Hands the added requests to the device. Submitting cannot fail: a
    /// request the device could not take stays in the channel, and `poll`
    /// submits it again. Every added request gets one completion from
    /// `poll`, and its buffer must be kept until then.
    fn submit(&mut self);

    fn poll(&mut self) -> Vec<(usize, bool)>;
    fn busy(&self) -> bool;
}

pub trait BlockDevice: Send + Sync {
    fn create_channel(&self) -> Result<Box<dyn IoChannel>>;
    fn sector_count(&self) -> u64;
    fn clone(&self) -> Box<dyn BlockDevice>;

    /// Logical sector size of the storage behind the device. Requests are
    /// counted in `SECTOR_SIZE` units whatever this is, but have to be
    /// aligned to it.
    fn logical_sector_size(&self) -> usize {
        crate::backends::SECTOR_SIZE
    }

    fn stripe_count(&self, stripe_sector_count: u64) -> usize {
        self.sector_count().div_ceil(stripe_sector_count) as usize
    }
}

impl Clone for Box<dyn BlockDevice> {
    fn clone(&self) -> Box<dyn BlockDevice> {
        self.as_ref().clone()
    }
}

mod bdev_crypt;
mod bdev_lazy;
mod bdev_null;
mod bdev_sync;
mod bdev_uring;
pub mod bgworker;
mod sector_size;
mod wait_for_completion;

#[cfg(test)]
pub(crate) mod bdev_test;

pub use bdev_lazy::{
    bgworker::LazyTask,
    device::LazyBlockDevice,
    metadata::{
        save::DEFAULT_STRIPE_SECTOR_COUNT_SHIFT,
        shared_state::SharedMetadataState,
        types::{metadata_flags, UbiMetadata, STRIPE_SECTOR_SIZE},
    },
    status_report::{StatusReport, StatusReporter},
};

pub use bdev_crypt::CryptBlockDevice;
pub use bdev_null::NullBlockDevice;
pub use bdev_sync::SyncBlockDevice;
pub use bdev_uring::UringBlockDevice;
pub use bgworker::{BgWorker, BgWorkerRequest};
pub(crate) use sector_size::checked_sector_size;
pub use sector_size::{detect_sector_size, detect_size, sector_size_of};
pub use wait_for_completion::wait_for_completion;
