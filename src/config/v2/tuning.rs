use serde::Deserialize;

use crate::{backends::SECTOR_SIZE, config::v2::MAX_NUM_QUEUES, ubiblk_error};

/// edk2 sends at most 1 GiB per request.
const MAX_LARGE_REQUEST_SIZE_LIMIT: u32 = 1 << 30;
const MAX_LARGE_REQUESTS_PER_QUEUE_LIMIT: usize = 8;

/// I/O engine selection.
#[derive(Debug, Clone, Deserialize, PartialEq, Default)]
#[serde(rename_all = "snake_case")]
pub enum IoEngine {
    #[default]
    IoUring,
    Sync,
}

pub const MAX_FETCH_RETRIES: u32 = 16384;
pub const MAX_FETCH_INITIAL_DELAY_MS: u64 = 60_000;
pub const MAX_FETCH_BACKOFF_MULTIPLIER: f64 = 10.0;
pub const MAX_FETCH_MAX_DELAY_MS: u64 = 3_600_000;

/// How a stripe whose fetch from the stripe source failed is retried.
#[derive(Debug, Clone, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct FetchRetryConfig {
    /// How many times a failed fetch is retried before the stripe is marked
    /// as failed.
    #[serde(default = "default_fetch_max_retries")]
    pub max_retries: u32,
    /// How long to wait before the first retry, in milliseconds.
    #[serde(default = "default_fetch_initial_delay_ms")]
    pub initial_delay_ms: u64,
    /// What the delay is multiplied by after each retry.
    #[serde(default = "default_fetch_backoff_multiplier")]
    pub backoff_multiplier: f64,
    /// The longest wait before a retry, in milliseconds.
    #[serde(default = "default_fetch_max_delay_ms")]
    pub max_delay_ms: u64,
}

impl Default for FetchRetryConfig {
    fn default() -> Self {
        Self {
            max_retries: default_fetch_max_retries(),
            initial_delay_ms: default_fetch_initial_delay_ms(),
            backoff_multiplier: default_fetch_backoff_multiplier(),
            max_delay_ms: default_fetch_max_delay_ms(),
        }
    }
}

impl FetchRetryConfig {
    pub fn validate(&self) -> crate::Result<()> {
        if self.max_retries > MAX_FETCH_RETRIES {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "fetch_retry.max_retries {} is out of range (must be 0..={MAX_FETCH_RETRIES})",
                    self.max_retries
                ),
            }));
        }
        if self.initial_delay_ms > MAX_FETCH_INITIAL_DELAY_MS {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "fetch_retry.initial_delay_ms {} is out of range (must be 0..={MAX_FETCH_INITIAL_DELAY_MS})",
                    self.initial_delay_ms
                ),
            }));
        }
        if !(1.0..=MAX_FETCH_BACKOFF_MULTIPLIER).contains(&self.backoff_multiplier) {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "fetch_retry.backoff_multiplier {} is out of range (must be 1..={MAX_FETCH_BACKOFF_MULTIPLIER})",
                    self.backoff_multiplier
                ),
            }));
        }
        if self.max_delay_ms < self.initial_delay_ms || self.max_delay_ms > MAX_FETCH_MAX_DELAY_MS {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "fetch_retry.max_delay_ms {} is out of range (must be initial_delay_ms..={MAX_FETCH_MAX_DELAY_MS})",
                    self.max_delay_ms
                ),
            }));
        }
        Ok(())
    }
}

/// Performance tuning knobs.
#[derive(Debug, Clone, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct TuningSection {
    #[serde(default = "default_num_queues")]
    pub num_queues: usize,
    #[serde(default = "default_queue_size")]
    pub queue_size: usize,
    #[serde(default = "default_seg_size_max")]
    pub seg_size_max: u32,
    #[serde(default = "default_seg_count_max")]
    pub seg_count_max: u32,
    /// Largest vhost request accepted above seg_count_max * seg_size_max,
    /// which drivers that do not negotiate seg_max and size_max, such as
    /// edk2, may send.
    #[serde(default = "default_max_large_request_size")]
    pub max_large_request_size: u32,
    /// How many such requests a vhost queue serves at a time.
    #[serde(default = "default_max_large_requests_per_queue")]
    pub max_large_requests_per_queue: usize,
    /// Advertised physical block size in bytes.
    #[serde(default = "default_io_size")]
    pub physical_block_size: u32,
    /// Advertised minimum efficient I/O size in bytes.
    #[serde(default = "default_io_size")]
    pub min_io_size: u32,
    /// Advertised optimal sustained I/O size in bytes.
    #[serde(default = "default_io_size")]
    pub opt_io_size: u32,
    #[serde(default = "default_poll_timeout_us")]
    pub poll_timeout_us: u64,
    #[serde(default)]
    pub cpus: Option<Vec<usize>>,
    #[serde(default)]
    pub io_engine: IoEngine,
    #[serde(default)]
    pub write_through: bool,
    /// Open the data file with O_DIRECT. Turning it off serves the volume
    /// through the host page cache, which is only allowed for disposable
    /// volumes.
    #[serde(default = "default_direct_io")]
    pub direct_io: bool,
    #[serde(default)]
    pub fetch_retry: FetchRetryConfig,
}

impl Default for TuningSection {
    fn default() -> Self {
        Self {
            num_queues: default_num_queues(),
            queue_size: default_queue_size(),
            seg_size_max: default_seg_size_max(),
            seg_count_max: default_seg_count_max(),
            max_large_request_size: default_max_large_request_size(),
            max_large_requests_per_queue: default_max_large_requests_per_queue(),
            physical_block_size: default_io_size(),
            min_io_size: default_io_size(),
            opt_io_size: default_io_size(),
            poll_timeout_us: default_poll_timeout_us(),
            cpus: None,
            io_engine: IoEngine::default(),
            write_through: false,
            direct_io: default_direct_io(),
            fetch_retry: FetchRetryConfig::default(),
        }
    }
}

impl TuningSection {
    pub fn validate(&self) -> crate::Result<()> {
        for (name, size) in [
            ("physical_block_size", self.physical_block_size),
            ("min_io_size", self.min_io_size),
            ("opt_io_size", self.opt_io_size),
        ] {
            if size < SECTOR_SIZE as u32 || !size.is_power_of_two() {
                return Err(ubiblk_error!(InvalidParameter {
                    description: format!(
                        "{name} {size} is invalid (must be a power of two, at least {SECTOR_SIZE} bytes)"
                    ),
                }));
            }
        }
        if self.min_io_size < self.physical_block_size {
            return Err(ubiblk_error!(InvalidParameter {
                description: "min_io_size must be at least physical_block_size".to_string(),
            }));
        }
        if self.min_io_size / SECTOR_SIZE as u32 > u16::MAX as u32 {
            return Err(ubiblk_error!(InvalidParameter {
                description: "min_io_size exceeds the virtio limit of 65535 logical blocks"
                    .to_string(),
            }));
        }
        if self.opt_io_size < self.min_io_size {
            return Err(ubiblk_error!(InvalidParameter {
                description: "opt_io_size must be at least min_io_size".to_string(),
            }));
        }
        if self.num_queues == 0 || self.num_queues > MAX_NUM_QUEUES {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "num_queues {} is out of range (must be 1..={})",
                    self.num_queues, MAX_NUM_QUEUES
                ),
            }));
        }
        if self.queue_size == 0 || self.queue_size > 65536 || !self.queue_size.is_power_of_two() {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "queue_size {} is invalid (must be a non-zero power of two, max 65536)",
                    self.queue_size
                )
            }));
        }
        if self.seg_size_max == 0 || self.seg_size_max > 1_048_576 {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "seg_size_max {} is out of range (must be 1..=1048576)",
                    self.seg_size_max
                )
            }));
        }
        if self.seg_count_max == 0 || self.seg_count_max > 256 {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "seg_count_max {} is out of range (must be 1..=256)",
                    self.seg_count_max
                )
            }));
        }
        if self.max_large_request_size > MAX_LARGE_REQUEST_SIZE_LIMIT {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "max_large_request_size {} is out of range (must be at most {MAX_LARGE_REQUEST_SIZE_LIMIT})",
                    self.max_large_request_size
                )
            }));
        }
        if self.max_large_requests_per_queue > MAX_LARGE_REQUESTS_PER_QUEUE_LIMIT {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "max_large_requests_per_queue {} is out of range (must be at most {MAX_LARGE_REQUESTS_PER_QUEUE_LIMIT})",
                    self.max_large_requests_per_queue
                )
            }));
        }
        if let Some(cpus) = &self.cpus {
            if cpus.len() != self.num_queues {
                return Err(ubiblk_error!(InvalidParameter {
                    description: format!(
                        "Length of cpus ({}) does not match num_queues ({})",
                        cpus.len(),
                        self.num_queues
                    )
                }));
            }
        }
        if self.poll_timeout_us > 10_000_000 {
            return Err(ubiblk_error!(InvalidParameter {
                description: format!(
                    "poll_timeout_us {} is out of range (must be 1..=10000000)",
                    self.poll_timeout_us
                )
            }));
        }
        self.fetch_retry.validate()
    }
}

fn default_num_queues() -> usize {
    1
}

fn default_queue_size() -> usize {
    64
}

fn default_seg_size_max() -> u32 {
    65536
}

fn default_seg_count_max() -> u32 {
    4
}

fn default_max_large_request_size() -> u32 {
    32 << 20
}

fn default_max_large_requests_per_queue() -> usize {
    1
}

fn default_io_size() -> u32 {
    4096
}

fn default_direct_io() -> bool {
    true
}

fn default_poll_timeout_us() -> u64 {
    1000
}

fn default_fetch_max_retries() -> u32 {
    3
}

fn default_fetch_initial_delay_ms() -> u64 {
    200
}

fn default_fetch_backoff_multiplier() -> f64 {
    2.0
}

fn default_fetch_max_delay_ms() -> u64 {
    60_000
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_tuning_section_is_valid() {
        let tuning = TuningSection::default();
        assert!(tuning.validate().is_ok());
    }

    #[test]
    fn fetch_retry_defaults_to_three_retries() {
        for input in ["", "[fetch_retry]"] {
            let tuning: TuningSection = toml::from_str(input).unwrap();
            assert_eq!(tuning.fetch_retry.max_retries, 3);
        }
    }

    #[test]
    fn fetch_retry_max_retries_is_limited() {
        for max_retries in [0, 1, MAX_FETCH_RETRIES] {
            let input = format!("[fetch_retry]\nmax_retries = {max_retries}");
            let tuning: TuningSection = toml::from_str(&input).unwrap();
            assert_eq!(tuning.fetch_retry.max_retries, max_retries);
            tuning.validate().unwrap();
        }

        let input = format!("[fetch_retry]\nmax_retries = {}", MAX_FETCH_RETRIES + 1);
        let tuning: TuningSection = toml::from_str(&input).unwrap();
        let err = tuning.validate().unwrap_err().to_string();
        assert!(err.contains("fetch_retry.max_retries"), "{err}");

        assert!(toml::from_str::<TuningSection>("[fetch_retry]\nmax_retries = -1").is_err());
        assert!(toml::from_str::<TuningSection>("[fetch_retry]\nretries = 1").is_err());
    }

    #[test]
    fn fetch_retry_initial_delay_defaults_to_200ms_and_is_limited() {
        let tuning: TuningSection = toml::from_str("[fetch_retry]").unwrap();
        assert_eq!(tuning.fetch_retry.initial_delay_ms, 200);

        for delay in [0, MAX_FETCH_INITIAL_DELAY_MS] {
            let input = format!("[fetch_retry]\ninitial_delay_ms = {delay}");
            let tuning: TuningSection = toml::from_str(&input).unwrap();
            assert_eq!(tuning.fetch_retry.initial_delay_ms, delay);
            tuning.validate().unwrap();
        }

        let input = format!(
            "[fetch_retry]\ninitial_delay_ms = {}",
            MAX_FETCH_INITIAL_DELAY_MS + 1
        );
        let tuning: TuningSection = toml::from_str(&input).unwrap();
        let err = tuning.validate().unwrap_err().to_string();
        assert!(err.contains("fetch_retry.initial_delay_ms"), "{err}");
    }

    #[test]
    fn fetch_retry_backoff_defaults_to_doubling_up_to_a_minute() {
        let tuning: TuningSection = toml::from_str("[fetch_retry]").unwrap();
        assert_eq!(tuning.fetch_retry.backoff_multiplier, 2.0);
        assert_eq!(tuning.fetch_retry.max_delay_ms, 60_000);
    }

    #[test]
    fn fetch_retry_backoff_is_limited() {
        for input in [
            "initial_delay_ms = 0\nmax_delay_ms = 0",
            "initial_delay_ms = 60000\nmax_delay_ms = 3600000",
            "initial_delay_ms = 500\nmax_delay_ms = 500",
            "backoff_multiplier = 1",
            "backoff_multiplier = 1.5",
            "backoff_multiplier = 10.0",
        ] {
            let input = format!("[fetch_retry]\n{input}");
            let tuning: TuningSection = toml::from_str(&input).unwrap();
            tuning.validate().unwrap();
        }

        for (input, field) in [
            ("initial_delay_ms = 500\nmax_delay_ms = 499", "max_delay_ms"),
            ("max_delay_ms = 3600001", "max_delay_ms"),
            ("backoff_multiplier = 0.99", "backoff_multiplier"),
            ("backoff_multiplier = 10.5", "backoff_multiplier"),
            ("backoff_multiplier = nan", "backoff_multiplier"),
            ("backoff_multiplier = inf", "backoff_multiplier"),
        ] {
            let input = format!("[fetch_retry]\n{input}");
            let tuning: TuningSection = toml::from_str(&input).unwrap();
            let err = tuning.validate().unwrap_err().to_string();
            assert!(
                err.contains(&format!("fetch_retry.{field}")),
                "{input}: {err}"
            );
        }
    }

    #[test]
    fn omitted_topology_fields_default_to_4k() {
        for input in ["", "physical_block_size = 512"] {
            let tuning: TuningSection = toml::from_str(input).unwrap();
            assert_eq!(
                tuning.physical_block_size,
                if input.is_empty() { 4096 } else { 512 }
            );
            assert_eq!(tuning.min_io_size, 4096);
            assert_eq!(tuning.opt_io_size, 4096);
            tuning.validate().unwrap();
        }
    }

    #[test]
    fn topology_rejects_zero_small_and_non_power_of_two_sizes() {
        for field in ["physical_block_size", "min_io_size", "opt_io_size"] {
            for size in [0, 256, 768] {
                let input = format!("{field} = {size}");
                let tuning: TuningSection = toml::from_str(&input).unwrap();
                let err = tuning.validate().unwrap_err().to_string();
                assert!(err.contains(field), "{input}: {err}");
            }
        }
    }

    #[test]
    fn topology_validates_ordering_and_virtio_field_limit() {
        for (input, expected_error) in [
            ("physical_block_size = 8192", "physical_block_size"),
            ("min_io_size = 8192", "opt_io_size"),
            (
                "min_io_size = 33554432\nopt_io_size = 33554432",
                "65535 logical blocks",
            ),
        ] {
            let tuning: TuningSection = toml::from_str(input).unwrap();
            let err = tuning.validate().unwrap_err().to_string();
            assert!(err.contains(expected_error), "{input}: {err}");
        }

        for input in [
            "physical_block_size = 512\nmin_io_size = 512\nopt_io_size = 512",
            "physical_block_size = 16777216\nmin_io_size = 16777216\nopt_io_size = 2147483648",
        ] {
            let tuning: TuningSection = toml::from_str(input).unwrap();
            tuning.validate().unwrap();
        }
    }

    #[test]
    fn tuning_section_rejects_invalid_num_queues() {
        let mut tuning = TuningSection {
            num_queues: 0,
            ..Default::default()
        };
        assert!(tuning.validate().is_err());
        tuning.num_queues = 257;
        assert!(tuning.validate().is_err());
    }

    #[test]
    fn tuning_section_rejects_invalid_queue_size() {
        let mut tuning = TuningSection {
            queue_size: 0,
            ..Default::default()
        };
        assert!(tuning.validate().is_err());
        tuning.queue_size = 3; // not a power of two
        assert!(tuning.validate().is_err());
        tuning.queue_size = 65537;
        assert!(tuning.validate().is_err());
    }

    #[test]
    fn tuning_section_rejects_invalid_seg_size_max() {
        let mut tuning = TuningSection {
            seg_size_max: 0,
            ..Default::default()
        };
        assert!(tuning.validate().is_err());
        tuning.seg_size_max = 1_048_577;
        assert!(tuning.validate().is_err());
    }

    #[test]
    fn tuning_section_rejects_invalid_seg_count_max() {
        let mut tuning = TuningSection {
            seg_count_max: 0,
            ..Default::default()
        };
        assert!(tuning.validate().is_err());
        tuning.seg_count_max = 257;
        assert!(tuning.validate().is_err());
    }

    #[test]
    fn tuning_section_rejects_invalid_max_large_requests_per_queue() {
        let mut tuning = TuningSection {
            max_large_requests_per_queue: 9,
            ..Default::default()
        };
        assert!(tuning.validate().is_err());
        tuning.max_large_requests_per_queue = 8;
        tuning.validate().unwrap();
    }

    #[test]
    fn tuning_section_rejects_invalid_max_large_request_size() {
        let mut tuning = TuningSection {
            seg_count_max: 64,
            seg_size_max: 1 << 20,
            ..Default::default()
        };
        tuning.validate().unwrap();
        tuning.max_large_request_size = (1 << 30) + 1;
        assert!(tuning.validate().is_err());
        tuning.max_large_request_size = 1 << 30;
        tuning.validate().unwrap();
    }

    #[test]
    fn tuning_section_rejects_mismatched_cpus_length() {
        let tuning = TuningSection {
            num_queues: 2,
            cpus: Some(vec![0]), // length does not match num_queues
            ..Default::default()
        };
        assert!(tuning.validate().is_err());
    }

    #[test]
    fn tuning_section_rejects_invalid_poll_timeout() {
        let tuning = TuningSection {
            poll_timeout_us: 10_000_001,
            ..Default::default()
        };
        assert!(tuning.validate().is_err());
    }
}
