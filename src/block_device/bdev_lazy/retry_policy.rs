use std::{
    cmp::Reverse,
    collections::{BinaryHeap, HashMap},
    time::{Duration, Instant},
};

use crate::config::v2::tuning::FetchRetryConfig;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum RetryDecision {
    Retry { attempt: u32, delay: Duration },
    GiveUp,
}

/// Decides whether a stripe whose fetch failed is fetched again, and when.
pub(super) struct RetryPolicy {
    max_retries: u32,
    delay: Duration,
    retries: HashMap<usize, u32>,
    /// Stripes to retry, earliest first, so that looking for due retries
    /// costs the same however many stripes wait.
    scheduled: BinaryHeap<Reverse<(Instant, usize)>>,
}

impl RetryPolicy {
    pub(super) fn new(config: &FetchRetryConfig) -> Self {
        RetryPolicy {
            max_retries: config.max_retries,
            delay: Duration::from_millis(config.initial_delay_ms),
            retries: HashMap::new(),
            scheduled: BinaryHeap::new(),
        }
    }

    pub(super) fn max_retries(&self) -> u32 {
        self.max_retries
    }

    pub(super) fn fetch_succeeded(&mut self, stripe_id: usize) {
        self.retries.remove(&stripe_id);
    }

    /// A stripe that is to be retried is scheduled, and `pop_due_retry`
    /// returns it once its time has come.
    pub(super) fn fetch_failed(&mut self, stripe_id: usize, now: Instant) -> RetryDecision {
        let retries = self.retries.entry(stripe_id).or_insert(0);
        if *retries < self.max_retries {
            *retries += 1;
            self.scheduled.push(Reverse((now + self.delay, stripe_id)));
            RetryDecision::Retry {
                attempt: *retries,
                delay: self.delay,
            }
        } else {
            self.retries.remove(&stripe_id);
            RetryDecision::GiveUp
        }
    }

    pub(super) fn next_retry_due(&self) -> Option<Instant> {
        self.scheduled.peek().map(|Reverse((due, _))| *due)
    }

    pub(super) fn pop_due_retry(&mut self, now: Instant) -> Option<usize> {
        let Reverse((due, stripe_id)) = *self.scheduled.peek()?;
        if due > now {
            return None;
        }
        self.scheduled.pop();
        Some(stripe_id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn policy(max_retries: u32) -> RetryPolicy {
        RetryPolicy::new(&FetchRetryConfig {
            max_retries,
            initial_delay_ms: 0,
        })
    }

    fn retry(attempt: u32) -> RetryDecision {
        RetryDecision::Retry {
            attempt,
            delay: Duration::ZERO,
        }
    }

    #[test]
    fn retries_until_the_limit_then_gives_up() {
        let mut policy = policy(3);
        let now = Instant::now();

        for attempt in 1..=3 {
            assert_eq!(policy.fetch_failed(7, now), retry(attempt));
        }
        assert_eq!(policy.fetch_failed(7, now), RetryDecision::GiveUp);
    }

    #[test]
    fn giving_up_resets_the_count() {
        let mut policy = policy(1);
        let now = Instant::now();

        assert_eq!(policy.fetch_failed(7, now), retry(1));
        assert_eq!(policy.fetch_failed(7, now), RetryDecision::GiveUp);
        assert_eq!(policy.fetch_failed(7, now), retry(1));
    }

    #[test]
    fn success_resets_the_count() {
        let mut policy = policy(3);
        let now = Instant::now();

        assert_eq!(policy.fetch_failed(7, now), retry(1));
        policy.fetch_succeeded(7);
        assert_eq!(policy.fetch_failed(7, now), retry(1));
    }

    #[test]
    fn stripes_are_counted_separately() {
        let mut policy = policy(1);
        let now = Instant::now();

        assert_eq!(policy.fetch_failed(1, now), retry(1));
        assert_eq!(policy.fetch_failed(2, now), retry(1));
        assert_eq!(policy.fetch_failed(1, now), RetryDecision::GiveUp);
        assert_eq!(policy.fetch_failed(2, now), RetryDecision::GiveUp);
    }

    #[test]
    fn zero_retries_gives_up_at_once() {
        let mut policy = policy(0);
        let now = Instant::now();

        assert_eq!(policy.fetch_failed(7, now), RetryDecision::GiveUp);
    }

    #[test]
    fn a_retry_is_due_at_once() {
        let mut policy = policy(3);
        let now = Instant::now();

        assert_eq!(policy.pop_due_retry(now), None);
        policy.fetch_failed(7, now);
        assert_eq!(policy.pop_due_retry(now), Some(7));
        assert_eq!(policy.pop_due_retry(now), None);
    }

    #[test]
    fn a_stripe_given_up_on_is_not_scheduled() {
        let mut policy = policy(0);
        let now = Instant::now();

        policy.fetch_failed(7, now);
        assert_eq!(policy.pop_due_retry(now), None);
    }

    #[test]
    fn retries_come_out_earliest_first_and_only_when_due() {
        let mut policy = policy(3);
        let now = Instant::now();
        let later = now + Duration::from_secs(1);

        policy.fetch_failed(1, later);
        policy.fetch_failed(2, now);
        assert_eq!(policy.pop_due_retry(now), Some(2));
        assert_eq!(policy.pop_due_retry(now), None);
        assert_eq!(policy.pop_due_retry(later), Some(1));
    }

    #[test]
    fn a_retry_is_due_after_the_delay() {
        let mut policy = RetryPolicy::new(&FetchRetryConfig {
            max_retries: 3,
            initial_delay_ms: 200,
        });
        let now = Instant::now();
        let delay = Duration::from_millis(200);

        assert_eq!(policy.next_retry_due(), None);
        assert_eq!(
            policy.fetch_failed(7, now),
            RetryDecision::Retry { attempt: 1, delay }
        );
        assert_eq!(policy.next_retry_due(), Some(now + delay));
        assert_eq!(policy.pop_due_retry(now + delay / 2), None);
        assert_eq!(policy.pop_due_retry(now + delay), Some(7));
        assert_eq!(policy.next_retry_due(), None);
    }
}
