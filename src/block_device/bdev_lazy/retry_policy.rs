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
    initial_delay: Duration,
    backoff_multiplier: f64,
    max_delay: Duration,
    retries: HashMap<usize, u32>,
    /// Stripes to retry, earliest first, so that looking for due retries
    /// costs the same however many stripes wait.
    scheduled: BinaryHeap<Reverse<(Instant, usize)>>,
}

impl RetryPolicy {
    pub(super) fn new(config: &FetchRetryConfig) -> Self {
        RetryPolicy {
            max_retries: config.max_retries,
            initial_delay: Duration::from_millis(config.initial_delay_ms),
            backoff_multiplier: config.backoff_multiplier,
            max_delay: Duration::from_millis(config.max_delay_ms),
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
            let attempt = *retries;
            let delay = self.delay(attempt);
            self.scheduled.push(Reverse((now + delay, stripe_id)));
            RetryDecision::Retry { attempt, delay }
        } else {
            self.retries.remove(&stripe_id);
            RetryDecision::GiveUp
        }
    }

    /// The delay before the given retry, counted from 1: the initial delay
    /// multiplied once per earlier retry, up to the maximum.
    fn delay(&self, attempt: u32) -> Duration {
        if self.initial_delay.is_zero() {
            return Duration::ZERO;
        }
        let exponent = i32::try_from(attempt - 1).unwrap_or(i32::MAX);
        let delay = self.initial_delay.as_secs_f64() * self.backoff_multiplier.powi(exponent);
        // The product is infinite for large exponents, which min() also caps.
        Duration::from_secs_f64(delay.min(self.max_delay.as_secs_f64()))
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
            ..Default::default()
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
            ..Default::default()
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

    fn delays(config: FetchRetryConfig) -> Vec<u64> {
        let mut policy = RetryPolicy::new(&config);
        let now = Instant::now();
        let mut delays = Vec::new();
        while let RetryDecision::Retry { delay, .. } = policy.fetch_failed(7, now) {
            delays.push(delay.as_millis() as u64);
        }
        delays
    }

    #[test]
    fn the_default_delays_double_from_200ms() {
        assert_eq!(delays(FetchRetryConfig::default()), vec![200, 400, 800]);
    }

    #[test]
    fn the_delay_grows_by_the_multiplier_up_to_the_maximum() {
        let config = FetchRetryConfig {
            max_retries: 6,
            initial_delay_ms: 100,
            backoff_multiplier: 3.0,
            max_delay_ms: 2000,
        };

        assert_eq!(delays(config), vec![100, 300, 900, 2000, 2000, 2000]);
    }

    #[test]
    fn a_multiplier_of_one_keeps_the_delay_constant() {
        let config = FetchRetryConfig {
            max_retries: 3,
            initial_delay_ms: 50,
            backoff_multiplier: 1.0,
            max_delay_ms: 2000,
        };

        assert_eq!(delays(config), vec![50, 50, 50]);
    }

    #[test]
    fn a_later_retry_is_scheduled_after_its_longer_delay() {
        let mut policy = RetryPolicy::new(&FetchRetryConfig::default());
        let now = Instant::now();

        policy.fetch_failed(7, now);
        assert_eq!(
            policy.pop_due_retry(now + Duration::from_millis(200)),
            Some(7)
        );
        policy.fetch_failed(7, now);
        assert_eq!(
            policy.next_retry_due(),
            Some(now + Duration::from_millis(400))
        );
    }

    #[test]
    fn a_success_starts_the_delays_over() {
        let mut policy = RetryPolicy::new(&FetchRetryConfig::default());
        let now = Instant::now();

        policy.fetch_failed(7, now);
        policy.fetch_failed(7, now);
        policy.fetch_succeeded(7);
        assert_eq!(
            policy.fetch_failed(7, now),
            RetryDecision::Retry {
                attempt: 1,
                delay: Duration::from_millis(200)
            }
        );
    }

    #[test]
    fn the_delay_stays_at_the_maximum_after_many_retries() {
        let config = FetchRetryConfig {
            max_retries: 16384,
            initial_delay_ms: 60_000,
            backoff_multiplier: 10.0,
            max_delay_ms: 3_600_000,
        };

        assert_eq!(delays(config).last(), Some(&3_600_000));
    }
}
