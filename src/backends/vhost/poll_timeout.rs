use std::time::Duration;

/// How long a queue thread keeps polling an idle queue before it sleeps.
///
/// Polling pays off when the next request arrives before the timeout: the
/// guest saves a notification and the request does not wait for the thread to
/// wake up. Otherwise it only burns CPU. A dynamic timeout follows the gaps
/// between requests, and never exceeds the configured timeout.
pub struct PollTimeout {
    current: Duration,
    max: Duration,
    dynamic: bool,
}

impl PollTimeout {
    pub fn new(max: Duration, dynamic: bool) -> Self {
        PollTimeout {
            current: max,
            max,
            dynamic,
        }
    }

    pub fn get(&self) -> Duration {
        self.current
    }

    /// Record that polling stopped too early: the thread slept and was
    /// notified of a request that came `idle` after the queue ran out of work.
    pub fn missed(&mut self, idle: Duration) {
        if !self.dynamic {
            return;
        }
        if idle <= self.max {
            // Waiting would have helped. Leave room for the next gap to be
            // somewhat longer.
            self.current = (idle * 2).min(self.max);
        } else {
            // No allowed timeout would have helped.
            self.current /= 2;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MAX: Duration = Duration::from_micros(1000);

    fn us(n: u64) -> Duration {
        Duration::from_micros(n)
    }

    #[test]
    fn starts_at_the_maximum() {
        assert_eq!(PollTimeout::new(MAX, true).get(), MAX);
    }

    #[test]
    fn fixed_timeout_never_changes() {
        let mut timeout = PollTimeout::new(MAX, false);
        timeout.missed(us(5000));
        timeout.missed(us(10));
        assert_eq!(timeout.get(), MAX);
    }

    #[test]
    fn long_gaps_halve_down_to_zero() {
        let mut timeout = PollTimeout::new(MAX, true);
        timeout.missed(us(1001));
        assert_eq!(timeout.get(), us(500));
        for _ in 0..40 {
            timeout.missed(us(5000));
        }
        assert_eq!(timeout.get(), Duration::ZERO);
    }

    #[test]
    fn short_gap_sets_twice_the_gap() {
        let mut timeout = PollTimeout::new(MAX, true);
        for _ in 0..40 {
            timeout.missed(us(5000));
        }
        timeout.missed(us(100));
        assert_eq!(timeout.get(), us(200));
    }

    #[test]
    fn never_exceeds_the_maximum() {
        let mut timeout = PollTimeout::new(MAX, true);
        timeout.missed(us(5000));
        timeout.missed(us(800));
        assert_eq!(timeout.get(), MAX);
        timeout.missed(MAX);
        assert_eq!(timeout.get(), MAX);
    }
}
