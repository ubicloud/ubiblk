use super::SharedMetadataState;
use serde::{Deserialize, Serialize};

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
struct StripesRecord {
    total: u64,
    source: u64,
    fetched: u64,
    /// Stripes whose fetch was given up on. They are still retried, so the
    /// count can go down.
    #[serde(default)]
    failed: u64,
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatusReport {
    stripes: StripesRecord,
}

impl StatusReport {
    pub fn new(total: u64, source: u64, fetched: u64, failed: u64) -> Self {
        StatusReport {
            stripes: StripesRecord {
                total,
                source,
                fetched,
                failed,
            },
        }
    }
}

#[derive(Debug, Clone)]
pub struct StatusReporter {
    shared_state: SharedMetadataState,
    target_sector_count: u64,
}

impl StatusReporter {
    pub fn new(shared_state: SharedMetadataState, target_sector_count: u64) -> Self {
        StatusReporter {
            shared_state,
            target_sector_count,
        }
    }

    pub fn report(&self) -> StatusReport {
        let stripe_sector_count = self.shared_state.stripe_sector_count();
        let total_stripes = self.target_sector_count.div_ceil(stripe_sector_count);
        StatusReport::new(
            total_stripes,
            self.shared_state.source_stripes(),
            self.shared_state.fetched_stripes(),
            self.shared_state.failed_stripes(),
        )
    }
}
