use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum RetryDecision {
    Retry { attempt: u8 },
    GiveUp,
}

/// Decides whether a stripe whose fetch failed is fetched again.
pub(super) struct RetryPolicy {
    max_retries: u8,
    retries: HashMap<usize, u8>,
}

impl RetryPolicy {
    pub(super) fn new(max_retries: u8) -> Self {
        RetryPolicy {
            max_retries,
            retries: HashMap::new(),
        }
    }

    pub(super) fn max_retries(&self) -> u8 {
        self.max_retries
    }

    pub(super) fn fetch_succeeded(&mut self, stripe_id: usize) {
        self.retries.remove(&stripe_id);
    }

    pub(super) fn fetch_failed(&mut self, stripe_id: usize) -> RetryDecision {
        let retries = self.retries.entry(stripe_id).or_insert(0);
        if *retries < self.max_retries {
            *retries += 1;
            RetryDecision::Retry { attempt: *retries }
        } else {
            self.retries.remove(&stripe_id);
            RetryDecision::GiveUp
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retries_until_the_limit_then_gives_up() {
        let mut policy = RetryPolicy::new(3);

        for attempt in 1..=3 {
            assert_eq!(policy.fetch_failed(7), RetryDecision::Retry { attempt });
        }
        assert_eq!(policy.fetch_failed(7), RetryDecision::GiveUp);
    }

    #[test]
    fn giving_up_resets_the_count() {
        let mut policy = RetryPolicy::new(1);

        assert_eq!(policy.fetch_failed(7), RetryDecision::Retry { attempt: 1 });
        assert_eq!(policy.fetch_failed(7), RetryDecision::GiveUp);
        assert_eq!(policy.fetch_failed(7), RetryDecision::Retry { attempt: 1 });
    }

    #[test]
    fn success_resets_the_count() {
        let mut policy = RetryPolicy::new(3);

        assert_eq!(policy.fetch_failed(7), RetryDecision::Retry { attempt: 1 });
        policy.fetch_succeeded(7);
        assert_eq!(policy.fetch_failed(7), RetryDecision::Retry { attempt: 1 });
    }

    #[test]
    fn stripes_are_counted_separately() {
        let mut policy = RetryPolicy::new(1);

        assert_eq!(policy.fetch_failed(1), RetryDecision::Retry { attempt: 1 });
        assert_eq!(policy.fetch_failed(2), RetryDecision::Retry { attempt: 1 });
        assert_eq!(policy.fetch_failed(1), RetryDecision::GiveUp);
        assert_eq!(policy.fetch_failed(2), RetryDecision::GiveUp);
    }

    #[test]
    fn zero_retries_gives_up_at_once() {
        let mut policy = RetryPolicy::new(0);

        assert_eq!(policy.fetch_failed(7), RetryDecision::GiveUp);
    }
}
