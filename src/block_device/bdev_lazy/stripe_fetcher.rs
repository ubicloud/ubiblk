use std::{
    collections::{hash_map::Entry, HashMap, VecDeque},
    time::{Duration, Instant},
};

use log::{debug, error, info, warn};

use super::super::*;

use crate::{
    block_device::SharedMetadataState,
    block_device::STRIPE_SECTOR_SIZE,
    stripe_source::{BlockDeviceStripeSource, StripeSource},
    utils::aligned_buffer_pool::AlignedBufferPool,
    Result,
};

const MAX_CONCURRENT_FETCHES: usize = 16;
const MAX_FETCH_RETRIES: u8 = 10;
/// The delay before the first retry. It doubles with each retry, up to
/// `MAX_RETRY_DELAY`, so the retries of a stripe span about three minutes.
const RETRY_BASE_DELAY: Duration = Duration::from_secs(1);
const MAX_RETRY_DELAY: Duration = Duration::from_secs(30);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FetchState {
    Queued,
    WaitingRetry,
    Fetching,
    Flushing,
    Fetched,
}

pub struct StripeFetcher {
    stripe_source: Box<dyn StripeSource>,
    fetch_target_channel: Box<dyn IoChannel>,
    source_sector_count: u64,
    target_sector_count: u64,
    stripe_sector_count: u64,
    fetch_queue: VecDeque<usize>,
    autofetch_queue: VecDeque<usize>,
    buffer_pool: AlignedBufferPool,
    shared_metadata_state: SharedMetadataState,
    stripe_states: HashMap<usize, FetchState>,
    stripe_fetch_retries: HashMap<usize, u8>,
    waiting_retries: Vec<(Instant, usize)>,
    retry_base_delay: Duration,
    allocated_buffers: HashMap<usize, SharedBuffer>,
    finished_fetches: Vec<(usize, bool)>,
    autofetch: bool,
    disconnected: bool,
    /// Flush each fetched stripe before publishing it. Without the flush, a
    /// crash can lose fetched data that the metadata marks as fetched.
    flush_fetches: bool,
}

impl StripeFetcher {
    pub fn new(
        stripe_source: Box<dyn StripeSource>,
        target_dev: &dyn BlockDevice,
        stripe_sector_count: u64,
        shared_metadata_state: SharedMetadataState,
        alignment: usize,
        autofetch: bool,
        flush_fetches: bool,
    ) -> Result<Self> {
        let fetch_target_channel = target_dev.create_channel()?;

        let stripe_size_u64 = stripe_sector_count
            .checked_mul(STRIPE_SECTOR_SIZE as u64)
            .ok_or_else(|| {
                crate::ubiblk_error!(InvalidParameter {
                    description: "stripe size too large".to_string(),
                })
            })?;
        let stripe_size = stripe_size_u64 as usize;

        let buffer_pool = AlignedBufferPool::new(alignment, MAX_CONCURRENT_FETCHES, stripe_size);
        let source_sector_count = stripe_source.sector_count();
        let target_sector_count = target_dev.sector_count();
        if target_sector_count < source_sector_count {
            return Err(crate::ubiblk_error!(InvalidParameter {
                description: format!(
                    "target device too small ({} sectors) for source device ({} sectors)",
                    target_sector_count, source_sector_count
                ),
            }));
        }

        let source_stripe_count = source_sector_count.div_ceil(stripe_sector_count);
        let autofetch_queue = if autofetch {
            (0..source_stripe_count as usize).collect()
        } else {
            VecDeque::new()
        };

        Ok(StripeFetcher {
            stripe_source,
            fetch_target_channel,
            source_sector_count,
            target_sector_count,
            stripe_sector_count,
            fetch_queue: VecDeque::new(),
            buffer_pool,
            shared_metadata_state,
            stripe_states: HashMap::new(),
            stripe_fetch_retries: HashMap::new(),
            waiting_retries: Vec::new(),
            retry_base_delay: RETRY_BASE_DELAY,
            allocated_buffers: HashMap::new(),
            finished_fetches: Vec::new(),
            autofetch,
            autofetch_queue,
            disconnected: false,
            flush_fetches,
        })
    }

    pub fn busy(&self) -> bool {
        !self.fetch_queue.is_empty()
            || self.stripe_source.busy()
            || self.fetch_target_channel.busy()
            || !self.finished_fetches.is_empty()
            || !self.autofetch_queue.is_empty()
    }

    /// Requests the stripe's source data. A write that replaces the whole
    /// stripe doesn't need it, so unless a fetch is already pending, the stripe
    /// is marked fetched without reading the source or writing the target.
    pub fn handle_fetch_request(&mut self, stripe_id: usize, whole_stripe_write: bool) {
        if self
            .shared_metadata_state
            .stripe_fetched_if_needed(stripe_id)
        {
            debug!("Stripe {stripe_id} already fetched or has no source data, skipping fetch");
            return;
        }

        if self.shared_metadata_state.stripe_fetch_state(stripe_id) == super::metadata::Failed {
            self.hasten_retry(stripe_id);
            return;
        }

        match self.stripe_states.entry(stripe_id) {
            Entry::Occupied(_) => {
                debug!("Stripe {stripe_id} has already been requested");
            }
            Entry::Vacant(entry) if whole_stripe_write => {
                debug!("Stripe {stripe_id} is replaced by a write, skipping fetch");
                entry.insert(FetchState::Fetched);
                self.finished_fetches.push((stripe_id, true));
            }
            Entry::Vacant(entry) => {
                debug!("Enqueueing stripe {stripe_id} for fetch");
                self.fetch_queue.push_back(stripe_id);
                entry.insert(FetchState::Queued);
            }
        }
    }

    pub fn update(&mut self) {
        self.update_at(Instant::now());
    }

    fn update_at(&mut self, now: Instant) {
        self.queue_due_retries(now);
        self.update_autofetch();
        self.start_fetches(now);
        self.poll_fetches(now);
    }

    /// How long until a stripe waiting to be retried is due. Such stripes
    /// don't make the fetcher busy, so its owner can sleep until then.
    pub fn next_retry_delay(&self) -> Option<Duration> {
        let due = self.waiting_retries.iter().map(|(due, _)| *due).min()?;
        Some(due.saturating_duration_since(Instant::now()))
    }

    #[cfg(test)]
    pub fn set_retry_base_delay(&mut self, delay: Duration) {
        self.retry_base_delay = delay;
    }

    /// Something asked for a stripe that was given up on, so don't make it
    /// wait for the whole delay between background retries.
    fn hasten_retry(&mut self, stripe_id: usize) {
        let soon = Instant::now() + self.retry_base_delay;
        for (due, waiting_stripe_id) in self.waiting_retries.iter_mut() {
            if *waiting_stripe_id == stripe_id && soon < *due {
                debug!("Stripe {stripe_id} was requested, retrying it sooner");
                *due = soon;
            }
        }
    }

    fn queue_due_retries(&mut self, now: Instant) {
        let mut i = 0;
        while i < self.waiting_retries.len() {
            let (due, stripe_id) = self.waiting_retries[i];
            if due <= now {
                self.waiting_retries.swap_remove(i);
                self.fetch_queue.push_back(stripe_id);
                self.stripe_states.insert(stripe_id, FetchState::Queued);
            } else {
                i += 1;
            }
        }
    }

    /// Half of the delay is random, so that stripes that failed together
    /// aren't retried together.
    fn retry_delay(&self, retry: u8) -> Duration {
        let delay = self
            .retry_base_delay
            .saturating_mul(1u32 << (retry - 1).min(16))
            .min(MAX_RETRY_DELAY);
        let half = delay / 2;
        half + half.mul_f64(fastrand::f64())
    }

    pub fn disconnect_from_source_if_all_fetched(&mut self) {
        if !self.disconnected
            && !self.busy()
            && self.shared_metadata_state.source_stripes()
                == self.shared_metadata_state.fetched_stripes()
        {
            let prev_source_sector_count = self.stripe_source.sector_count();
            let result =
                BlockDeviceStripeSource::new(NullBlockDevice::new(), self.stripe_sector_count);
            // NullBlockDevice always succeeds, so we can ignore errors here
            if let Ok(source) = result {
                self.stripe_source = Box::new(source);
                if prev_source_sector_count != 0 {
                    info!("All stripes fetched, disconnected from source device");
                }
                self.disconnected = true;
            }
        }
    }

    pub fn source_stripe_count(&self) -> u64 {
        self.source_sector_count.div_ceil(self.stripe_sector_count)
    }

    pub fn take_finished_fetches(&mut self) -> Vec<(usize, bool)> {
        std::mem::take(&mut self.finished_fetches)
    }

    pub fn enable_autofetch(&mut self) {
        if self.autofetch {
            return;
        }
        self.autofetch = true;
        self.autofetch_queue = (0..self.source_stripe_count() as usize).collect();
        info!(
            "autofetch enabled at runtime; queued {} stripes",
            self.autofetch_queue.len()
        );
    }

    pub fn update_autofetch(&mut self) {
        if self.autofetch && self.fetch_queue.is_empty() {
            if let Some(stripe_id) = self.autofetch_queue.pop_front() {
                self.handle_fetch_request(stripe_id, false);
            }
        }
    }

    fn start_fetches(&mut self, now: Instant) {
        while !self.fetch_queue.is_empty() && self.buffer_pool.has_available() {
            let stripe_id = self.fetch_queue.pop_front().unwrap();
            let buf = self.buffer_pool.get_buffer().unwrap();
            self.allocated_buffers.insert(stripe_id, buf.clone());
            if let Err(e) = self.stripe_source.request(stripe_id, buf.clone()) {
                error!("Failed to request stripe {stripe_id} from source: {e:?}");
                self.fetch_completed(stripe_id, false, now);
                continue;
            }

            self.stripe_states.insert(stripe_id, FetchState::Fetching);
        }
    }

    fn poll_fetches(&mut self, now: Instant) {
        // Overall fetching logic (assuming things go well):
        // 1. Read from the source channel.
        // 2. Write to the target channel.
        // 3. Flush the target channel, unless flush_fetches is off.
        // 4. Mark the stripe as fetched in the shared state.

        // Handle completions from the source channel. Did any fetches from the
        // source complete? Start writing the successful ones to the target.
        for (stripe_id, success) in self.stripe_source.poll() {
            let buf = match self.allocated_buffers.get(&stripe_id) {
                Some(buf) => buf.clone(),
                None => {
                    error!("Received completion for unknown stripe {stripe_id}");
                    continue;
                }
            };

            if !success || !self.start_write(buf, stripe_id) {
                self.fetch_completed(stripe_id, false, now);
            }
        }

        // Handle completions from the target channel. We'll start flushing the
        // ones that were successfully written to the target.
        for (stripe_id, success) in self.fetch_target_channel.poll() {
            if !success {
                self.fetch_completed(stripe_id, false, now);
                continue;
            }

            match self.stripe_states.get(&stripe_id) {
                Some(FetchState::Fetching) if !self.flush_fetches => {
                    self.fetch_completed(stripe_id, true, now);
                }
                Some(FetchState::Fetching) => {
                    debug!("Stripe {stripe_id} write completed, flushing...");
                    if self.start_flush(stripe_id) {
                        self.stripe_states.insert(stripe_id, FetchState::Flushing);
                    } else {
                        self.fetch_completed(stripe_id, false, now);
                        continue;
                    }
                }
                Some(FetchState::Flushing) => {
                    self.fetch_completed(stripe_id, success, now);
                }
                _ => {
                    error!("Unexpected state for stripe {stripe_id} after write");
                }
            }
        }
    }

    fn start_write(&mut self, buf: SharedBuffer, stripe_id: usize) -> bool {
        let stripe_sector_offset = stripe_id as u64 * self.stripe_sector_count;
        let stripe_sector_count = self
            .stripe_sector_count
            .min(self.target_sector_count - stripe_sector_offset);

        self.fetch_target_channel.add_write(
            stripe_sector_offset,
            stripe_sector_count as u32,
            buf,
            stripe_id,
        );

        if let Err(e) = self.fetch_target_channel.submit() {
            error!("Failed to submit write for stripe {stripe_id}: {e:?}");
            false
        } else {
            true
        }
    }

    fn start_flush(&mut self, stripe_id: usize) -> bool {
        self.fetch_target_channel.add_flush(stripe_id);

        if let Err(e) = self.fetch_target_channel.submit() {
            error!("Failed to submit flush for stripe {stripe_id}: {e:?}");
            false
        } else {
            true
        }
    }

    fn fetch_completed(&mut self, stripe_id: usize, success: bool, now: Instant) {
        debug!("Fetch completed for stripe {stripe_id}, success={success}");

        if let Some(buf) = self.allocated_buffers.remove(&stripe_id) {
            self.buffer_pool.return_buffer(&buf);
        } else {
            error!("No buffer allocated for stripe {stripe_id} on completion");
        }

        if success {
            if self.shared_metadata_state.stripe_fetch_state(stripe_id) == super::metadata::Failed {
                info!("Stripe {stripe_id} fetched after it was reported as failed");
            }
            self.stripe_states.insert(stripe_id, FetchState::Fetched);
            self.stripe_fetch_retries.remove(&stripe_id);
            self.finished_fetches.push((stripe_id, true));
            return;
        }

        let retries = self.stripe_fetch_retries.entry(stripe_id).or_insert(0);
        let delay = if *retries < MAX_FETCH_RETRIES {
            *retries += 1;
            let retry = *retries;
            let delay = self.retry_delay(retry);
            warn!("Retrying stripe {stripe_id} in {delay:?}, attempt {retry}");
            delay
        } else {
            // I/O on the stripe fails from here on, but the source may still
            // recover, so keep trying.
            let delay = self.retry_delay(MAX_FETCH_RETRIES);
            if self.shared_metadata_state.stripe_fetch_state(stripe_id) != super::metadata::Failed {
                error!(
                    "Stripe {stripe_id} failed after {MAX_FETCH_RETRIES} retries, \
                     will keep retrying it every {MAX_RETRY_DELAY:?}"
                );
                self.shared_metadata_state.set_stripe_failed(stripe_id);
                self.finished_fetches.push((stripe_id, false));
            }
            delay
        };
        self.waiting_retries.push((now + delay, stripe_id));
        self.stripe_states
            .insert(stripe_id, FetchState::WaitingRetry);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::block_device::bdev_test::TestBlockDevice;
    use crate::stripe_source::BlockDeviceStripeSource;

    struct TestState {
        source_dev: Box<TestBlockDevice>,
        target_dev: Box<TestBlockDevice>,
        fetcher: StripeFetcher,
    }

    fn prep(autofetch: bool) -> TestState {
        prep_with(autofetch, true)
    }

    fn prep_with(autofetch: bool, flush_fetches: bool) -> TestState {
        let source_size: u64 = 1024 * 1024; // 1 MiB
        let target_size: u64 = 2 * 1024 * 1024; // 2 MiB
        let stripe_sector_count_shift = 3; // 8 sectors per stripe
        let stripe_sector_count = 1u64 << stripe_sector_count_shift;

        let source_dev = Box::new(TestBlockDevice::new(source_size));
        let target_dev = Box::new(TestBlockDevice::new(target_size));

        let stripe_source = Box::new(
            BlockDeviceStripeSource::new(source_dev.clone(), stripe_sector_count).unwrap(),
        );

        let metadata = UbiMetadata::new(
            stripe_sector_count_shift,
            target_dev.stripe_count(stripe_sector_count),
            source_dev.stripe_count(stripe_sector_count),
        );

        let shared_metadata_state = SharedMetadataState::new(&metadata);

        let fetcher = StripeFetcher::new(
            stripe_source,
            &*target_dev,
            stripe_sector_count,
            shared_metadata_state.clone(),
            STRIPE_SECTOR_SIZE,
            autofetch,
            flush_fetches,
        )
        .unwrap();

        TestState {
            source_dev,
            target_dev,
            fetcher,
        }
    }

    #[test]
    fn test_basic_fetch() {
        let mut state = prep(false);
        state.fetcher.handle_fetch_request(0, false);
        for _ in 0..10 {
            state.fetcher.update();
        }
        let finished = state.fetcher.take_finished_fetches();
        assert_eq!(finished.len(), 1);
        assert_eq!(finished[0], (0, true));

        let source_metrics = state.source_dev.metrics.read().unwrap();
        assert_eq!(source_metrics.reads, 1);
        assert_eq!(source_metrics.writes, 0);
        assert_eq!(source_metrics.flushes, 0);

        let target_metrics = state.target_dev.metrics.read().unwrap();
        assert_eq!(target_metrics.reads, 0);
        assert_eq!(target_metrics.writes, 1);
        assert_eq!(target_metrics.flushes, 1);
    }

    #[test]
    fn fetch_without_flush() {
        let mut state = prep_with(false, false);
        state
            .source_dev
            .write(0, &[0xAAu8; STRIPE_SECTOR_SIZE], STRIPE_SECTOR_SIZE);
        state.fetcher.handle_fetch_request(0, false);
        for _ in 0..10 {
            state.fetcher.update();
        }
        assert_eq!(state.fetcher.take_finished_fetches(), vec![(0, true)]);

        let target_metrics = state.target_dev.metrics.read().unwrap();
        assert_eq!(target_metrics.writes, 1);
        assert_eq!(target_metrics.flushes, 0);
        let mem = state.target_dev.mem.read().unwrap();
        assert_eq!(&mem[..STRIPE_SECTOR_SIZE], &[0xAAu8; STRIPE_SECTOR_SIZE]);
    }

    #[test]
    fn whole_stripe_write_skips_the_fetch() {
        let mut state = prep(false);
        state.fetcher.handle_fetch_request(0, true);
        for _ in 0..10 {
            state.fetcher.update();
        }
        assert_eq!(state.fetcher.take_finished_fetches(), vec![(0, true)]);
        assert_eq!(state.source_dev.metrics.read().unwrap().reads, 0);
        assert_eq!(state.target_dev.metrics.read().unwrap().writes, 0);
    }

    #[test]
    fn whole_stripe_write_does_not_skip_a_pending_fetch() {
        let mut state = prep(false);
        state.fetcher.handle_fetch_request(0, false);
        state.fetcher.handle_fetch_request(0, true);
        for _ in 0..10 {
            state.fetcher.update();
        }
        assert_eq!(state.fetcher.take_finished_fetches(), vec![(0, true)]);
        assert_eq!(state.source_dev.metrics.read().unwrap().reads, 1);
        assert_eq!(state.target_dev.metrics.read().unwrap().writes, 1);
    }

    // Once the pool has cycled, a fetch reuses a dirty buffer: the part of the
    // last stripe the source does not have must still land as zeroes.
    #[test]
    fn a_partial_final_source_stripe_lands_zero_padded() {
        let shift = 3u8;
        let stripe_sectors = 1u64 << shift;
        let stripe_len = stripe_sectors as usize * STRIPE_SECTOR_SIZE;
        let full = MAX_CONCURRENT_FETCHES;

        let source_dev = Box::new(TestBlockDevice::new(
            (full * stripe_len) as u64 + STRIPE_SECTOR_SIZE as u64,
        ));
        let target_dev = Box::new(TestBlockDevice::new(((full + 1) * stripe_len) as u64));
        source_dev.write(0, &vec![0xAAu8; full * stripe_len], full * stripe_len);
        source_dev.write(
            full * stripe_len,
            &[0xBBu8; STRIPE_SECTOR_SIZE],
            STRIPE_SECTOR_SIZE,
        );

        let stripe_source =
            Box::new(BlockDeviceStripeSource::new(source_dev.clone(), stripe_sectors).unwrap());
        let metadata = UbiMetadata::new(
            shift,
            target_dev.stripe_count(stripe_sectors),
            source_dev.stripe_count(stripe_sectors),
        );
        let mut fetcher = StripeFetcher::new(
            stripe_source,
            &*target_dev,
            stripe_sectors,
            SharedMetadataState::new(&metadata),
            STRIPE_SECTOR_SIZE,
            false,
            true,
        )
        .unwrap();

        for stripe_id in 0..=full {
            fetcher.handle_fetch_request(stripe_id, false);
            for _ in 0..10 {
                fetcher.update();
            }
        }

        let mut expected = vec![0xBBu8; STRIPE_SECTOR_SIZE];
        expected.extend(vec![0u8; stripe_len - STRIPE_SECTOR_SIZE]);
        let mem = target_dev.mem.read().unwrap();
        assert_eq!(&mem[full * stripe_len..], expected.as_slice());
    }

    #[test]
    fn test_repeat_requests_ignored() {
        let mut state = prep(false);
        state.fetcher.handle_fetch_request(1, false);
        for _ in 0..10 {
            state.fetcher.update();
        }
        let finished = state.fetcher.take_finished_fetches();
        assert_eq!(finished.len(), 1);
        assert_eq!(finished[0], (1, true));

        state.fetcher.handle_fetch_request(1, false);
        for _ in 0..10 {
            state.fetcher.update();
        }
        let finished = state.fetcher.take_finished_fetches();
        assert_eq!(finished.len(), 0);

        let source_metrics = state.source_dev.metrics.read().unwrap();
        assert_eq!(source_metrics.reads, 1);
        assert_eq!(source_metrics.writes, 0);
        assert_eq!(source_metrics.flushes, 0);

        let target_metrics = state.target_dev.metrics.read().unwrap();
        assert_eq!(target_metrics.reads, 0);
        assert_eq!(target_metrics.writes, 1);
        assert_eq!(target_metrics.flushes, 1);
    }

    #[test]
    fn test_autofetch() {
        let mut state = prep(true);
        let finished = state.fetcher.take_finished_fetches();
        assert_eq!(finished.len(), 0);
        for _ in 0..1000 {
            state.fetcher.update();
        }
        let mut finished = state.fetcher.take_finished_fetches();
        let source_stripe_count = state.fetcher.source_stripe_count() as usize;
        assert_eq!(finished.len(), source_stripe_count);
        finished.sort_by_key(|(stripe_id, _)| *stripe_id);
        for (idx, (stripe_id, success)) in finished.iter().enumerate() {
            assert!(*stripe_id == idx);
            assert!(success);
        }
    }

    #[test]
    fn test_autofetch_can_be_enabled_at_runtime() {
        let mut state = prep(false);
        for _ in 0..100 {
            state.fetcher.update();
        }
        assert_eq!(state.fetcher.take_finished_fetches().len(), 0);

        state.fetcher.enable_autofetch();
        for _ in 0..1000 {
            state.fetcher.update();
        }
        let mut finished = state.fetcher.take_finished_fetches();
        let source_stripe_count = state.fetcher.source_stripe_count() as usize;
        assert_eq!(finished.len(), source_stripe_count);
        finished.sort_by_key(|(stripe_id, _)| *stripe_id);
        for (idx, (stripe_id, success)) in finished.iter().enumerate() {
            assert_eq!(*stripe_id, idx);
            assert!(success);
        }
    }

    #[test]
    fn test_runtime_autofetch_skips_already_fetched_stripes() {
        let mut state = prep(false);
        state.fetcher.handle_fetch_request(1, false);
        for _ in 0..100 {
            state.fetcher.update();
        }
        let first = state.fetcher.take_finished_fetches();
        assert_eq!(first.len(), 1);
        assert_eq!(first[0].0, 1);

        state.fetcher.enable_autofetch();
        for _ in 0..1000 {
            state.fetcher.update();
        }
        let rest = state.fetcher.take_finished_fetches();
        let source_stripe_count = state.fetcher.source_stripe_count() as usize;
        assert_eq!(rest.len(), source_stripe_count - 1);
        assert!(rest.iter().all(|(stripe_id, _)| *stripe_id != 1));
    }

    #[test]
    fn test_enabling_autofetch_twice_does_not_requeue() {
        let mut state = prep(false);
        state.fetcher.enable_autofetch();
        for _ in 0..10 {
            state.fetcher.update();
        }
        let queued = state.fetcher.autofetch_queue.len();
        assert!(queued < state.fetcher.source_stripe_count() as usize);

        state.fetcher.enable_autofetch();
        assert_eq!(state.fetcher.autofetch_queue.len(), queued);
    }

    #[test]
    fn test_autofetch_prioritizes_manual() {
        let mut state = prep(true);
        for _ in 0..20 {
            state.fetcher.update();
        }
        let mut finished = state.fetcher.take_finished_fetches();
        assert!(!finished.is_empty());

        // We shouldn't have finished the following stripes in the first 20
        // cycles yet.
        let priority_list = vec![100, 110, 122];
        for stripe_id in &priority_list {
            assert!(finished.iter().all(|(sid, _)| *sid != *stripe_id));
        }

        // Now request those specifically.
        for stripe_id in &priority_list {
            state.fetcher.handle_fetch_request(*stripe_id, false);
        }

        for _ in 0..20 {
            state.fetcher.update();
        }
        let finished_2nd_batch = state.fetcher.take_finished_fetches();

        // The explicit requests should have been prioritized and completed.
        for stripe_id in &priority_list {
            assert!(finished_2nd_batch[..priority_list.len() + 1]
                .iter()
                .any(|(sid, _)| *sid == *stripe_id));
        }

        finished.extend(finished_2nd_batch);

        // Now process until all the autofetches are done.
        for _ in 0..1000 {
            state.fetcher.update();
        }

        finished.extend(state.fetcher.take_finished_fetches());

        let source_stripe_count = state.fetcher.source_stripe_count() as usize;
        assert_eq!(finished.len(), source_stripe_count);
        finished.sort_by_key(|(stripe_id, _)| *stripe_id);
        for (idx, (stripe_id, success)) in finished.iter().enumerate() {
            assert!(*stripe_id == idx);
            assert!(success);
        }
    }

    fn fail_fetch(state: &mut TestState, stripe_id: usize, now: Instant) {
        let buf = state.fetcher.buffer_pool.get_buffer().unwrap();
        state.fetcher.allocated_buffers.insert(stripe_id, buf);
        state.fetcher.fetch_completed(stripe_id, false, now);
    }

    #[test]
    fn test_retry_logic() {
        let mut state = prep(false);
        let now = Instant::now();

        for retry in 1..=MAX_FETCH_RETRIES {
            fail_fetch(&mut state, 0, now);
            assert_eq!(
                state.fetcher.stripe_states.get(&0),
                Some(&FetchState::WaitingRetry)
            );
            assert_eq!(state.fetcher.stripe_fetch_retries.get(&0), Some(&retry));
            assert!(!state.fetcher.shared_metadata_state.is_stripe_failed(0));
            state.fetcher.waiting_retries.clear();
        }

        fail_fetch(&mut state, 0, now);
        assert!(state.fetcher.shared_metadata_state.is_stripe_failed(0));
        assert_eq!(state.fetcher.take_finished_fetches(), vec![(0, false)]);
    }

    fn give_up_on_stripe(state: &mut TestState, stripe_id: usize, now: Instant) {
        for _ in 0..=MAX_FETCH_RETRIES {
            state.fetcher.waiting_retries.clear();
            fail_fetch(state, stripe_id, now);
        }
        assert!(state
            .fetcher
            .shared_metadata_state
            .is_stripe_failed(stripe_id));
        assert_eq!(
            state.fetcher.take_finished_fetches(),
            vec![(stripe_id, false)]
        );
    }

    #[test]
    fn a_stripe_that_was_given_up_on_is_still_retried() {
        let mut state = prep(false);
        let now = Instant::now();
        give_up_on_stripe(&mut state, 0, now);

        let (due, stripe_id) = state.fetcher.waiting_retries[0];
        assert_eq!(stripe_id, 0);
        assert!(due >= now + MAX_RETRY_DELAY / 2 && due <= now + MAX_RETRY_DELAY);

        // Another failure is not reported again.
        state.fetcher.waiting_retries.clear();
        fail_fetch(&mut state, 0, now);
        assert!(state.fetcher.take_finished_fetches().is_empty());
        assert_eq!(state.fetcher.waiting_retries.len(), 1);

        for _ in 0..10 {
            state.fetcher.update_at(now + MAX_RETRY_DELAY);
        }
        assert_eq!(state.fetcher.take_finished_fetches(), vec![(0, true)]);
    }

    #[test]
    fn a_request_for_a_failed_stripe_hastens_its_retry() {
        let mut state = prep(false);
        let now = Instant::now();
        give_up_on_stripe(&mut state, 0, now);
        let (due, _) = state.fetcher.waiting_retries[0];

        state.fetcher.handle_fetch_request(0, false);
        let (hastened, _) = state.fetcher.waiting_retries[0];
        assert!(hastened < due);
        assert!(hastened <= Instant::now() + RETRY_BASE_DELAY);

        // A stripe failed by someone else has no retry to hasten.
        state.fetcher.shared_metadata_state.set_stripe_failed(1);
        state.fetcher.handle_fetch_request(1, false);
        assert_eq!(state.fetcher.waiting_retries.len(), 1);
        assert!(state.fetcher.fetch_queue.is_empty());
    }

    #[test]
    fn a_failed_fetch_is_retried_only_after_its_delay() {
        let mut state = prep(false);
        let now = Instant::now();

        fail_fetch(&mut state, 0, now);
        let (due, stripe_id) = state.fetcher.waiting_retries[0];
        assert_eq!(stripe_id, 0);
        assert!(due >= now + RETRY_BASE_DELAY / 2 && due <= now + RETRY_BASE_DELAY);
        assert!(!state.fetcher.busy());
        assert!(state.fetcher.next_retry_delay().is_some());

        state.fetcher.update_at(due - Duration::from_millis(1));
        assert_eq!(
            state.fetcher.stripe_states.get(&0),
            Some(&FetchState::WaitingRetry)
        );

        for _ in 0..10 {
            state.fetcher.update_at(due);
        }
        assert_eq!(state.fetcher.take_finished_fetches(), vec![(0, true)]);
        assert!(state.fetcher.next_retry_delay().is_none());
    }

    #[test]
    fn retry_delays_double_up_to_the_maximum() {
        let state = prep(false);
        for (retry, expected) in [(1, 1), (2, 2), (3, 4), (5, 16), (6, 30), (10, 30)] {
            let expected = Duration::from_secs(expected);
            for _ in 0..20 {
                let delay = state.fetcher.retry_delay(retry);
                assert!(
                    delay >= expected / 2 && delay <= expected,
                    "retry {retry}: {delay:?}"
                );
            }
        }
    }

    #[test]
    fn test_disconnects_when_all_fetched() {
        let mut state = prep(false);
        let source_stripe_count = state.fetcher.source_stripe_count() as usize;

        // Not done yet
        state.fetcher.disconnect_from_source_if_all_fetched();
        assert_ne!(state.fetcher.stripe_source.sector_count(), 0);
        assert!(!state.fetcher.disconnected);

        // Mark all fetched
        for stripe_id in 0..source_stripe_count {
            state.fetcher.shared_metadata_state.set_stripe_header(
                stripe_id,
                metadata_flags::FETCHED | metadata_flags::HAS_SOURCE,
            );
        }

        // Now should disconnect
        state.fetcher.disconnect_from_source_if_all_fetched();
        assert_eq!(state.fetcher.stripe_source.sector_count(), 0);
        assert!(state.fetcher.disconnected);
    }
}
