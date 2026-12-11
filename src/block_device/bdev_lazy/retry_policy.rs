use std::{collections::HashMap, time::Duration};

use crate::config::v2::tuning::FetchRetryConfig;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum RetryDecision {
    Retry { attempt: u32, delay: Duration },
    GiveUp,
}

/// Decides whether a stripe whose fetch failed is fetched again.
pub(super) struct RetryPolicy {
    max_retries: u32,
    initial_delay: Duration,
    backoff_multiplier: f64,
    max_delay: Duration,
    retries: HashMap<usize, u32>,
}

impl RetryPolicy {
    pub(super) fn new(config: &FetchRetryConfig) -> Self {
        RetryPolicy {
            max_retries: config.max_retries,
            initial_delay: Duration::from_millis(config.initial_delay_ms),
            backoff_multiplier: config.backoff_multiplier,
            max_delay: Duration::from_millis(config.max_delay_ms),
            retries: HashMap::new(),
        }
    }

    pub(super) fn max_retries(&self) -> u32 {
        self.max_retries
    }

    pub(super) fn fetch_succeeded(&mut self, stripe_id: usize) {
        self.retries.remove(&stripe_id);
    }

    pub(super) fn fetch_failed(&mut self, stripe_id: usize) -> RetryDecision {
        let retries = self.retries.entry(stripe_id).or_insert(0);
        if *retries < self.max_retries {
            *retries += 1;
            let attempt = *retries;
            RetryDecision::Retry {
                attempt,
                delay: self.delay(attempt),
            }
        } else {
            self.retries.remove(&stripe_id);
            RetryDecision::GiveUp
        }
    }

    fn delay(&self, attempt: u32) -> Duration {
        if self.initial_delay.is_zero() {
            return Duration::ZERO;
        }
        let exponent = i32::try_from(attempt - 1).unwrap_or(i32::MAX);
        let delay = self.initial_delay.as_secs_f64() * self.backoff_multiplier.powi(exponent);
        // The product is infinite for large exponents, which min() also caps.
        Duration::from_secs_f64(delay.min(self.max_delay.as_secs_f64()))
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

    fn delays(config: FetchRetryConfig) -> Vec<u64> {
        let mut policy = RetryPolicy::new(&config);
        let mut delays = Vec::new();
        while let RetryDecision::Retry { delay, .. } = policy.fetch_failed(7) {
            delays.push(delay.as_millis() as u64);
        }
        delays
    }

    #[test]
    fn retries_until_the_limit_then_gives_up() {
        let mut policy = policy(3);

        for attempt in 1..=3 {
            assert_eq!(policy.fetch_failed(7), retry(attempt));
        }
        assert_eq!(policy.fetch_failed(7), RetryDecision::GiveUp);
    }

    #[test]
    fn giving_up_resets_the_count() {
        let mut policy = policy(1);

        assert_eq!(policy.fetch_failed(7), retry(1));
        assert_eq!(policy.fetch_failed(7), RetryDecision::GiveUp);
        assert_eq!(policy.fetch_failed(7), retry(1));
    }

    #[test]
    fn success_resets_the_count() {
        let mut policy = policy(3);

        assert_eq!(policy.fetch_failed(7), retry(1));
        policy.fetch_succeeded(7);
        assert_eq!(policy.fetch_failed(7), retry(1));
    }

    #[test]
    fn stripes_are_counted_separately() {
        let mut policy = policy(1);

        assert_eq!(policy.fetch_failed(1), retry(1));
        assert_eq!(policy.fetch_failed(2), retry(1));
        assert_eq!(policy.fetch_failed(1), RetryDecision::GiveUp);
        assert_eq!(policy.fetch_failed(2), RetryDecision::GiveUp);
    }

    #[test]
    fn zero_retries_gives_up_at_once() {
        let mut policy = policy(0);

        assert_eq!(policy.fetch_failed(7), RetryDecision::GiveUp);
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
    fn a_success_starts_the_delays_over() {
        let mut policy = RetryPolicy::new(&FetchRetryConfig::default());

        policy.fetch_failed(7);
        policy.fetch_failed(7);
        policy.fetch_succeeded(7);
        assert_eq!(
            policy.fetch_failed(7),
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
