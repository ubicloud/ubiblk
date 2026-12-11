use super::{
    metadata::shared_state::SharedMetadataState, metadata_flusher::MetadataFlusher,
    stripe_fetcher::StripeFetcher,
};

use crate::{
    block_device::BlockDevice, config::v2::tuning::FetchRetryConfig, stripe_source::StripeSource,
    Result,
};
use log::error;
use std::time::Duration;

pub struct LazyTask {
    stripe_fetcher: StripeFetcher,
    metadata_flusher: MetadataFlusher,
    metadata_state: SharedMetadataState,
}

impl LazyTask {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        stripe_source: Box<dyn StripeSource>,
        target_dev: &dyn BlockDevice,
        metadata_dev: &dyn BlockDevice,
        alignment: usize,
        autofetch: bool,
        disposable_volume_optimizations: bool,
        fetch_retry: &FetchRetryConfig,
        metadata_state: SharedMetadataState,
    ) -> Result<Self> {
        let source_sector_count = stripe_source.sector_count();
        let metadata_flusher = MetadataFlusher::new(
            metadata_dev,
            source_sector_count,
            metadata_state.clone(),
            !disposable_volume_optimizations,
            !disposable_volume_optimizations,
        )?;
        let stripe_fetcher = StripeFetcher::new(
            stripe_source,
            target_dev,
            metadata_state.stripe_sector_count(),
            metadata_state.clone(),
            alignment,
            autofetch,
            !disposable_volume_optimizations,
            fetch_retry,
        )?;
        Ok(LazyTask {
            stripe_fetcher,
            metadata_flusher,
            metadata_state,
        })
    }

    pub fn shared_state(&self) -> SharedMetadataState {
        self.metadata_state.clone()
    }

    pub fn fetch_stripe(&mut self, stripe_id: usize, whole_stripe_write: bool) {
        self.stripe_fetcher
            .handle_fetch_request(stripe_id, whole_stripe_write);
    }

    pub fn set_stripe_written(&mut self, stripe_id: usize) {
        self.metadata_flusher.set_stripe_written(stripe_id);
    }

    pub fn start_autofetch(&mut self) {
        self.stripe_fetcher.enable_autofetch();
    }

    pub fn update(&mut self) {
        self.stripe_fetcher.update();
        for (stripe_id, success) in self.stripe_fetcher.take_finished_fetches() {
            if success {
                self.metadata_flusher.set_stripe_fetched(stripe_id);
            } else {
                error!("Stripe {stripe_id} fetch failed");
            }
        }
        self.metadata_flusher.update();
        for stripe in self.metadata_flusher.take_failed_stripes() {
            self.metadata_state.set_stripe_failed(stripe);
        }
        self.stripe_fetcher.disconnect_from_source_if_all_fetched();
    }

    pub fn busy(&self) -> bool {
        self.stripe_fetcher.busy() || self.metadata_flusher.busy()
    }

    /// How long a task that isn't busy may sleep before it has work again.
    pub fn next_wakeup(&self) -> Option<Duration> {
        self.stripe_fetcher.next_retry_delay()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        block_device::{
            bdev_lazy::SharedMetadataState, bdev_test::TestBlockDevice, BgWorker, BgWorkerRequest,
            NullBlockDevice, UbiMetadata,
        },
        stripe_source,
    };
    use std::sync::mpsc::channel;

    fn build_bg_worker_with_source(
        stripe_source: Box<dyn StripeSource>,
        initial_delay_ms: u64,
    ) -> (
        BgWorker,
        std::sync::mpsc::Sender<BgWorkerRequest>,
        SharedMetadataState,
    ) {
        let stripe_sector_count_shift = 11;
        let target_dev = TestBlockDevice::new(1024 * 1024);
        let metadata_dev = TestBlockDevice::new(1024 * 1024);
        let metadata = UbiMetadata::new(stripe_sector_count_shift, 16, 16);
        metadata.save_to_bdev(&metadata_dev).unwrap();
        let metadata_state = {
            let metadata = UbiMetadata::load_from_bdev(&metadata_dev).expect("load metadata");
            SharedMetadataState::new(&metadata)
        };

        let (tx, rx) = channel();
        let lazy = LazyTask::new(
            stripe_source,
            &target_dev,
            &metadata_dev,
            4096,
            false,
            false,
            &FetchRetryConfig {
                initial_delay_ms,
                ..Default::default()
            },
            metadata_state.clone(),
        )
        .unwrap();

        let mut worker = BgWorker::new(rx);
        worker.set_lazy_task(lazy);

        (worker, tx, metadata_state)
    }

    #[test]
    fn bg_worker_supports_null_source() {
        let stripe_sector_count_shift = 11;
        let stripe_sector_count = 1u64 << stripe_sector_count_shift;
        let source_dev = NullBlockDevice::new();
        let target_dev = TestBlockDevice::new(1024 * 1024);
        let metadata_dev = TestBlockDevice::new(1024 * 1024);
        let stripe_source = Box::new(
            stripe_source::BlockDeviceStripeSource::new(source_dev, stripe_sector_count).unwrap(),
        );

        let metadata = UbiMetadata::new(stripe_sector_count_shift, 16, 0);
        metadata.save_to_bdev(&metadata_dev).unwrap();

        let metadata_state = {
            let metadata = UbiMetadata::load_from_bdev(&metadata_dev).expect("load metadata");
            SharedMetadataState::new(&metadata)
        };

        LazyTask::new(
            stripe_source,
            &target_dev,
            &metadata_dev,
            4096,
            false,
            false,
            &FetchRetryConfig::default(),
            metadata_state,
        )
        .expect("a lazy task should support a null source device");
    }

    #[test]
    fn bg_worker_marks_failed_stripes_with_flaky_source() {
        let stripe_sector_count_shift = 11;
        let stripe_sector_count = 1u64 << stripe_sector_count_shift;
        let source_dev = TestBlockDevice::new(1024 * 1024);
        let base_source =
            stripe_source::BlockDeviceStripeSource::new(source_dev.clone(), stripe_sector_count)
                .unwrap();
        let flaky_source =
            stripe_source::FlakyStripeSource::new(Box::new(base_source), vec![(0, 4)]);

        let (mut bg_worker, sender, metadata_state) =
            build_bg_worker_with_source(Box::new(flaky_source), 0);
        sender
            .send(BgWorkerRequest::Fetch {
                stripe_id: 0,
                whole_stripe_write: false,
            })
            .unwrap();
        bg_worker.receive_requests(false);

        for _ in 0..100 {
            bg_worker.update();
        }

        assert!(metadata_state.is_stripe_failed(0));
    }

    #[test]
    fn the_worker_wakes_up_to_retry_a_failed_fetch() {
        let stripe_sector_count = 1u64 << 11;
        let source_dev = TestBlockDevice::new(1024 * 1024);
        let base_source =
            stripe_source::BlockDeviceStripeSource::new(source_dev.clone(), stripe_sector_count)
                .unwrap();
        let flaky_source =
            stripe_source::FlakyStripeSource::new(Box::new(base_source), vec![(0, 2)]);
        let (mut bg_worker, sender, metadata_state) =
            build_bg_worker_with_source(Box::new(flaky_source), 10);
        sender
            .send(BgWorkerRequest::Fetch {
                stripe_id: 0,
                whole_stripe_write: false,
            })
            .unwrap();

        let stopper = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(500));
            sender.send(BgWorkerRequest::Shutdown).unwrap();
        });
        bg_worker.run();
        stopper.join().unwrap();

        assert!(metadata_state.stripe_fetched(0));
    }

    #[test]
    fn a_start_autofetch_request_fetches_without_a_fetch_request() {
        let stripe_sector_count = 1u64 << 11;
        let source_dev = TestBlockDevice::new(1024 * 1024);
        let stripe_source = Box::new(
            stripe_source::BlockDeviceStripeSource::new(source_dev.clone(), stripe_sector_count)
                .unwrap(),
        );

        let (mut bg_worker, sender, metadata_state) = build_bg_worker_with_source(stripe_source, 0);
        assert_eq!(metadata_state.fetched_stripes(), 0);

        sender.send(BgWorkerRequest::StartAutofetch).unwrap();
        bg_worker.receive_requests(true);

        for _ in 0..100 {
            bg_worker.update();
        }

        assert!(metadata_state.stripe_fetched(0));
        assert_eq!(metadata_state.fetched_stripes(), 1);
    }
}
