use std::{
    cmp,
    fs::{File, OpenOptions},
    os::unix::fs::{OpenOptionsExt, PermissionsExt},
    path::{Path, PathBuf},
    sync::mpsc::{channel, Receiver, Sender},
};

use log::{error, info, warn};
use nix::fcntl::OFlag;
use nix::sys::statfs::statfs;
use ubiblk_macros::error_context;

use crate::{
    block_device::{
        self, BgWorker, BgWorkerRequest, BlockDevice, LazyTask, SharedMetadataState,
        StatusReporter, SyncBlockDevice, UbiMetadata, UringBlockDevice,
    },
    config::v2::{self, tuning::FetchRetryConfig},
    stripe_source::{StripeSource, StripeSourceBuilder},
    utils::aligned_buffer::BUFFER_ALIGNMENT,
    Result, ResultExt,
};

pub mod io_tracking;
mod legacy_metadata;
pub mod rpc;

pub use legacy_metadata::convert_legacy_metadata;

pub const SECTOR_SIZE: usize = 512;

struct BgWorkerConfig {
    target_dev: Box<dyn BlockDevice>,
    stripe_source_builder: Box<StripeSourceBuilder>,
    metadata_dev: Box<dyn BlockDevice>,
    alignment: usize,
    autofetch: bool,
    disposable_volume_optimizations: bool,
    fetch_retry: FetchRetryConfig,
    shared_state: SharedMetadataState,
    receiver: Receiver<BgWorkerRequest>,
}

pub struct BackendEnv {
    bdev: Box<dyn BlockDevice>,
    bgworker_config: Option<BgWorkerConfig>,
    bgworker_sender: Option<Sender<BgWorkerRequest>>,
    bgworker_thread: Option<std::thread::JoinHandle<()>>,
    alignment: usize,
    config: v2::Config,
    status_reporter: Option<StatusReporter>,
    io_trackers: Vec<io_tracking::IoTracker>,
}

impl BackendEnv {
    #[error_context("Failed to build backend environment")]
    pub fn build(config: &v2::Config) -> Result<Self> {
        let alignment = Self::determine_alignment(&config.device.data_path)?;

        let disk_device = build_block_device(&config.device.data_path, config, false)
            .context("Failed to build disk device")?;
        ensure_disk_sector_size(config, disk_device.as_ref())?;
        let metadata_device = config
            .device
            .metadata_path
            .as_ref()
            .map(|path| {
                build_block_device(path, config, false).context("Failed to build metadata device")
            })
            .transpose()?;

        match metadata_device {
            None => Ok(BackendEnv {
                bdev: disk_device,
                bgworker_config: None,
                bgworker_sender: None,
                bgworker_thread: None,
                alignment,
                config: config.clone(),
                status_reporter: None,
                io_trackers: Self::build_io_trackers(config),
            }),
            Some(metadata_dev) => {
                Self::build_with_bgworker(disk_device, metadata_dev, config, alignment)
            }
        }
    }

    #[error_context("Failed to run bgworker thread")]
    pub fn run_bgworker_thread(&mut self) -> Result<()> {
        if let Some(config) = self.bgworker_config.take() {
            let (startup_sender, startup_receiver) = channel();
            self.bgworker_thread = Some(Self::spawn_bgworker_thread(config, startup_sender)?);

            let startup_status = startup_receiver.recv().map_err(|e| {
                crate::ubiblk_error!(ChannelError {
                    reason: format!("Failed to receive bgworker startup status: {e}"),
                })
            })?;
            startup_status?;
        }

        Ok(())
    }

    pub fn stop_bgworker_thread(&mut self) {
        if let Some(ch) = self.bgworker_sender.take() {
            if let Err(e) = ch.send(BgWorkerRequest::Shutdown) {
                error!("Failed to send shutdown request to bgworker: {e}");
            }
        }

        if let Some(handle) = self.bgworker_thread.take() {
            if let Err(e) = handle.join() {
                error!("Failed to join bgworker thread: {e:?}");
            }
        }
    }

    pub fn status_reporter(&self) -> Option<StatusReporter> {
        self.status_reporter.clone()
    }

    pub fn bgworker_sender(&self) -> Option<Sender<BgWorkerRequest>> {
        self.bgworker_sender.clone()
    }

    pub fn io_trackers(&self) -> &Vec<io_tracking::IoTracker> {
        &self.io_trackers
    }

    pub fn config(&self) -> &v2::Config {
        &self.config
    }

    pub fn alignment(&self) -> usize {
        self.alignment
    }

    pub fn bdev(&self) -> Box<dyn BlockDevice> {
        self.bdev.clone()
    }

    fn build_with_bgworker(
        disk_device: Box<dyn BlockDevice>,
        metadata_device: Box<dyn BlockDevice>,
        config: &v2::Config,
        alignment: usize,
    ) -> Result<Self> {
        let metadata = UbiMetadata::load_from_bdev(metadata_device.as_ref())?;
        if metadata.sector_size() != disk_device.logical_sector_size() {
            return Err(crate::ubiblk_error!(MetadataError {
                description: format!(
                    "Metadata was initialized for {}-byte sectors, but {} has {}-byte sectors",
                    metadata.sector_size(),
                    config.device.data_path.display(),
                    disk_device.logical_sector_size()
                ),
            }));
        }
        let shared_state = SharedMetadataState::new(&metadata);
        let status_reporter = StatusReporter::new(shared_state.clone(), disk_device.sector_count());

        let (bgworker_sender, bgworker_receiver) = channel();

        let bdev_lazy = Self::build_bdev_lazy(
            disk_device.clone(),
            config,
            bgworker_sender.clone(),
            shared_state.clone(),
        )?;

        let stripe_source_builder = Box::new(StripeSourceBuilder::new(
            config.clone(),
            shared_state.stripe_sector_count(),
            metadata.has_fetched_all_stripes(),
        ));

        let bgworker_config = BgWorkerConfig {
            target_dev: disk_device,
            stripe_source_builder,
            metadata_dev: metadata_device,
            alignment,
            autofetch: config
                .stripe_source
                .as_ref()
                .is_some_and(|stripe_source| stripe_source.autofetch()),
            disposable_volume_optimizations: config.danger_zone.disposable_volume_optimizations(),
            fetch_retry: config.tuning.fetch_retry.clone(),
            shared_state,
            receiver: bgworker_receiver,
        };

        Ok(BackendEnv {
            bdev: bdev_lazy,
            bgworker_config: Some(bgworker_config),
            bgworker_sender: Some(bgworker_sender),
            bgworker_thread: None,
            alignment,
            config: config.clone(),
            status_reporter: Some(status_reporter),
            io_trackers: Self::build_io_trackers(config),
        })
    }

    #[error_context("Failed to determine filesystem alignment for path: {:?}", path)]
    fn determine_alignment(path: &Path) -> Result<usize> {
        let stat = statfs(path).map_err(|e| {
            crate::ubiblk_error!(InvalidParameter {
                description: format!("Failed to statfs {}: {e}", path.display()),
            })
        })?;

        Ok(cmp::max(BUFFER_ALIGNMENT, stat.block_size() as usize))
    }

    #[error_context("Failed to build lazy block device")]
    fn build_bdev_lazy(
        disk_device: Box<dyn BlockDevice>,
        config: &v2::Config,
        bgworker_sender: Sender<BgWorkerRequest>,
        shared_state: SharedMetadataState,
    ) -> Result<Box<dyn BlockDevice>> {
        let raw_image_device = if config
            .stripe_source
            .as_ref()
            .is_none_or(|stripe_source| stripe_source.copy_on_read())
        {
            None
        } else {
            build_raw_image_device(config)?
        };

        let skip_whole_stripe_fetch = config.danger_zone.disposable_volume_optimizations();
        if skip_whole_stripe_fetch {
            warn!(
                "Disposable volume optimizations are enabled. Discard this volume when the backend exits, even after a clean shutdown."
            );
        }

        let lazy_bdev = block_device::LazyBlockDevice::new(
            disk_device,
            raw_image_device,
            bgworker_sender,
            shared_state,
            config.device.track_written,
            skip_whole_stripe_fetch,
        )?;

        Ok(lazy_bdev)
    }

    fn build_io_trackers(config: &v2::Config) -> Vec<io_tracking::IoTracker> {
        (0..config.tuning.num_queues)
            .map(|_| io_tracking::IoTracker::new(config.tuning.queue_size))
            .collect()
    }

    fn spawn_bgworker_thread(
        config: BgWorkerConfig,
        startup_sender: Sender<Result<()>>,
    ) -> Result<std::thread::JoinHandle<()>> {
        std::thread::Builder::new()
            .name("bgworker".to_string())
            .spawn(move || match Self::build_bgworker(config) {
                Ok(mut worker) => {
                    if let Err(send_err) = startup_sender.send(Ok(())) {
                        error!("Failed to send bgworker startup success: {send_err}");
                    } else {
                        info!("Bgworker thread started successfully");
                        worker.run();
                    }
                }
                Err(e) => {
                    let startup_result = Err(e).context("Failed to build bgworker");
                    if let Err(send_err) = startup_sender.send(startup_result) {
                        error!("Failed to send bgworker startup error to main thread: {send_err}. Original error: {:?}", send_err.0);
                    }
                }
            })
            .map_err(|e| {
                error!("Failed to spawn bgworker thread: {e}");
                crate::ubiblk_error!(ThreadCreation { source: e })
            })
    }

    fn build_bgworker(config: BgWorkerConfig) -> Result<BgWorker> {
        let BgWorkerConfig {
            target_dev,
            stripe_source_builder,
            metadata_dev,
            alignment,
            autofetch,
            disposable_volume_optimizations,
            fetch_retry,
            shared_state,
            receiver,
        } = config;

        let stripe_source = match stripe_source_builder.build() {
            Ok(source) => source,
            Err(e) => {
                error!("Failed to build stripe source: {e}");
                return Err(e);
            }
        };
        ensure_source_sector_size(stripe_source.as_ref(), target_dev.as_ref())?;

        let lazy = LazyTask::new(
            stripe_source,
            &*target_dev,
            &*metadata_dev,
            alignment,
            autofetch,
            disposable_volume_optimizations,
            &fetch_retry,
            shared_state,
        )?;
        let mut worker = BgWorker::new(receiver);
        worker.set_lazy_task(lazy);
        Ok(worker)
    }
}

impl Drop for BackendEnv {
    fn drop(&mut self) {
        self.stop_bgworker_thread();
    }
}

pub fn run_backend_loop<F>(
    config: &v2::Config,
    backend_name: &str,
    loop_forever: bool,
    mut serve: F,
) -> Result<()>
where
    F: FnMut(&BackendEnv) -> Result<()>,
{
    info!(
        "Starting {backend_name} backend. Process ID: {}",
        std::process::id()
    );

    let mut backend_env = BackendEnv::build(config)?;
    backend_env.run_bgworker_thread()?;

    let _rpc_handle = if let Some(path) = config.device.rpc_socket.as_ref() {
        let status_reporter = backend_env.status_reporter();
        let io_trackers = backend_env.io_trackers().clone();
        let bgworker_sender = backend_env.bgworker_sender();
        Some(rpc::start_rpc_server(
            path,
            status_reporter,
            io_trackers,
            bgworker_sender,
        )?)
    } else {
        None
    };

    if loop_forever {
        loop {
            serve(&backend_env)?;
        }
    } else {
        serve(&backend_env)?;
    }

    Ok(())
}

/// Fail unless a stripe source that records a sector size has the disk's.
/// Unlike a raw image, whose bytes stay where they are, a remote volume's
/// partition offsets are counted in the source's sectors.
pub(crate) fn ensure_source_sector_size(
    source: &dyn StripeSource,
    disk: &dyn BlockDevice,
) -> Result<()> {
    match source.sector_size() {
        Some(source_sector_size) if source_sector_size != disk.logical_sector_size() => {
            Err(crate::ubiblk_error!(MetadataError {
                description: format!(
                    "Stripe source has {source_sector_size}-byte sectors, but the disk has {}-byte \
                     sectors",
                    disk.logical_sector_size()
                ),
            }))
        }
        _ => Ok(()),
    }
}

/// Fail unless the disk has the logical sector size the guest's data is
/// laid out in.
#[error_context("Disk does not have the configured sector size")]
pub(crate) fn ensure_disk_sector_size(config: &v2::Config, disk: &dyn BlockDevice) -> Result<()> {
    let disk_sector_size = disk.logical_sector_size();
    if disk_sector_size != config.device.sector_size {
        return Err(crate::ubiblk_error!(InvalidParameter {
            description: format!(
                "device.sector_size is {}, but {} has {disk_sector_size}-byte sectors",
                config.device.sector_size,
                config.device.data_path.display()
            ),
        }));
    }
    Ok(())
}

pub fn init_metadata(config: &v2::Config, stripe_sector_count_shift: u8) -> Result<()> {
    let metadata_path = config.device.metadata_path.as_ref().ok_or_else(|| {
        crate::ubiblk_error!(InvalidParameter {
            description: "metadata_path is none".to_string(),
        })
    })?;

    let disk_bdev = build_block_device(&config.device.data_path, config, false)
        .context("Failed to build disk block device")?;
    ensure_disk_sector_size(config, disk_bdev.as_ref())?;
    let stripe_sector_count = 1u64 << stripe_sector_count_shift;
    let base_stripe_count = disk_bdev.stripe_count(stripe_sector_count);

    let metadata = if config.stripe_source.is_none() {
        // No image source
        UbiMetadata::new(stripe_sector_count_shift, base_stripe_count, 0)
    } else {
        let stripe_source =
            StripeSourceBuilder::new(config.clone(), stripe_sector_count, false).build()?;
        ensure_source_sector_size(stripe_source.as_ref(), disk_bdev.as_ref())?;
        UbiMetadata::new_from_stripe_source(
            stripe_sector_count_shift,
            base_stripe_count,
            stripe_source.as_ref(),
        )
    }
    .with_sector_size(disk_bdev.logical_sector_size())?;

    ensure_metadata_file(metadata_path, metadata.metadata_size())?;

    let metadata_bdev = build_block_device(metadata_path, config, false)
        .context("Failed to build metadata block device")?;
    metadata.save_to_bdev(metadata_bdev.as_ref())?;
    Ok(())
}

#[error_context("Failed to ensure metadata file exists with secure permissions")]
fn ensure_metadata_file(path: &Path, minimum_size: usize) -> Result<()> {
    let mut created = false;
    let file = match OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .custom_flags(OFlag::O_NOFOLLOW.bits())
        .mode(0o600)
        .open(path)
    {
        Ok(file) => {
            created = true;
            file
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => OpenOptions::new()
            .read(true)
            .write(true)
            .custom_flags(OFlag::O_NOFOLLOW.bits())
            .open(path)
            .with_context(|| format!("Failed to open metadata file {}", path.display()))?,
        Err(e) => return Err(crate::ubiblk_error!(IoError { source: e })),
    };

    let stat_result = file
        .metadata()
        .with_context(|| format!("Failed to stat metadata file {}", path.display()))?;
    if !stat_result.file_type().is_file() {
        return Err(crate::ubiblk_error!(InvalidParameter {
            description: format!("Metadata path {} is not a regular file", path.display()),
        }));
    }

    let mut permissions = stat_result.permissions();
    if permissions.mode() & 0o7777 != 0o600 {
        permissions.set_mode(0o600);
        file.set_permissions(permissions).with_context(|| {
            format!(
                "Failed to set metadata file permissions on {}",
                path.display()
            )
        })?;
    }

    // The file is opened for direct I/O, which only reaches whole sectors.
    let sector_size = block_device::sector_size_of(&stat_result)? as u64;
    let size = stat_result
        .len()
        .max(minimum_size as u64)
        .next_multiple_of(sector_size);
    if stat_result.len() < size {
        file.set_len(size).with_context(|| {
            format!(
                "Failed to resize metadata file {} to {} bytes",
                path.display(),
                size
            )
        })?;
    }

    file.sync_all()
        .with_context(|| format!("Failed to sync metadata file {}", path.display()))?;

    if created {
        let parent = path.parent().ok_or_else(|| {
            crate::ubiblk_error!(InvalidParameter {
                description: format!("Metadata file path {} has no parent", path.display()),
            })
        })?;

        File::open(parent)
            .with_context(|| format!("Failed to open metadata parent dir {}", parent.display()))?
            .sync_all()
            .with_context(|| format!("Failed to sync metadata parent dir {}", parent.display()))?;
    }

    Ok(())
}

#[error_context("Failed to create I/O engine device")]
fn create_io_engine_device(
    engine: v2::tuning::IoEngine,
    path: PathBuf,
    queue_size: usize,
    readonly: bool,
    direct_io: bool,
    write_through: bool,
) -> Result<Box<dyn BlockDevice>> {
    match engine {
        v2::tuning::IoEngine::IoUring => Ok(UringBlockDevice::new(
            path.to_path_buf(),
            queue_size,
            readonly,
            direct_io,
            write_through,
        )?
        .with_disk_sector_size()?),
        v2::tuning::IoEngine::Sync => {
            Ok(
                SyncBlockDevice::new(path.to_path_buf(), readonly, direct_io, write_through)?
                    .with_disk_sector_size()?,
            )
        }
    }
}

pub fn build_raw_image_device(config: &v2::Config) -> Result<Option<Box<dyn BlockDevice>>> {
    if let Some(path) = config
        .stripe_source
        .as_ref()
        .and_then(|stripe_source| stripe_source.raw_image_path())
    {
        let readonly = true;
        Ok(Some(create_io_engine_device(
            config.tuning.io_engine.clone(),
            path.to_path_buf(),
            config.tuning.queue_size.max(64),
            readonly,
            true,
            config.tuning.write_through,
        )?))
    } else {
        Ok(None)
    }
}

/// Disposable volumes only need writes to be visible during this backend run.
fn sync_io(config: &v2::Config) -> bool {
    config.tuning.write_through && !config.danger_zone.disposable_volume_optimizations()
}

pub fn build_block_device(
    path: &Path,
    config: &v2::Config,
    readonly: bool,
) -> Result<Box<dyn BlockDevice>> {
    let mut block_device: Box<dyn BlockDevice> = create_io_engine_device(
        config.tuning.io_engine.clone(),
        PathBuf::from(path),
        config.tuning.queue_size,
        readonly,
        config.tuning.direct_io,
        sync_io(config),
    )?;

    if let Some(encryption) = &config.encryption {
        let xts_key = config
            .secrets
            .get(encryption.xts_key.id())
            .ok_or_else(|| {
                crate::ubiblk_error!(InvalidParameter {
                    description: format!(
                        "Encryption secret '{}' is missing",
                        encryption.xts_key.id()
                    ),
                })
            })?
            .as_bytes();
        let (key1, key2) = xts_key.split_at(32);
        block_device =
            block_device::CryptBlockDevice::new(block_device, key1.to_vec(), key2.to_vec())?;
    }

    Ok(block_device)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::block_device::bdev_test::TestBlockDevice;
    use crate::config::v2::stripe_source::StripeSourceConfig;
    use crate::config::v2::{self, DeviceSection};
    use std::os::unix::fs::symlink;
    use std::os::unix::fs::PermissionsExt;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    pub(super) struct LoopDevice(pub PathBuf);

    impl LoopDevice {
        /// Needs root.
        pub(super) fn attach(file: &Path, args: &[&str]) -> Self {
            let output = std::process::Command::new("losetup")
                .args(["--find", "--show"])
                .args(args)
                .arg(file)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            Self(String::from_utf8(output.stdout).unwrap().trim().into())
        }
    }

    impl Drop for LoopDevice {
        fn drop(&mut self) {
            let _ = std::process::Command::new("losetup")
                .arg("--detach")
                .arg(&self.0)
                .status();
        }
    }

    pub(super) fn test_config(
        data_path: &Path,
        metadata_path: Option<&Path>,
        stripe_source: Option<StripeSourceConfig>,
    ) -> v2::Config {
        v2::Config {
            device: DeviceSection {
                data_path: data_path.to_path_buf(),
                metadata_path: metadata_path.map(|path| path.to_path_buf()),
                vhost_socket: None,
                rpc_socket: None,
                device_id: "ubiblk".to_string(),
                track_written: false,
                sector_size: block_device::detect_sector_size(data_path)
                    .or_else(|_| block_device::detect_sector_size(Path::new(".")))
                    .unwrap(),
            },
            tuning: v2::tuning::TuningSection {
                queue_size: 128,
                ..Default::default()
            },
            encryption: None,
            danger_zone: v2::DangerZone {
                enabled: true,
                allow_unencrypted_disk: true,
                allow_inline_plaintext_secrets: true,
                allow_secret_over_regular_file: true,
                allow_unencrypted_connection: true,
                allow_env_secrets: false,
                allow_disposable_volume_optimizations: false,
            },
            stripe_source,
            secrets: std::collections::HashMap::new(),
        }
    }

    /// `size` rounded up to the sector size of the device under `path`.
    fn whole_sectors(path: &Path, size: u64) -> u64 {
        size.next_multiple_of(block_device::detect_sector_size(path).unwrap() as u64)
    }

    #[test]
    fn build_backend_env_no_metadata() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let config = test_config(disk_file.path(), None, None);

        let result = BackendEnv::build(&config);
        assert!(result.is_ok());
    }

    #[test]
    fn backend_starts_with_fetched_stripes_and_unavailable_source() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("metadata"), []).unwrap();
        let sector_size = block_device::detect_sector_size(&dir.path().join("metadata")).unwrap();
        let mut metadata = UbiMetadata::new(3, 2, 2)
            .with_sector_size(sector_size)
            .unwrap();
        for header in &mut metadata.stripe_headers {
            *header |= block_device::metadata_flags::FETCHED;
        }
        let metadata_size = whole_sectors(
            &dir.path().join("metadata"),
            metadata.metadata_size() as u64,
        );
        let mut bytes = vec![0; metadata_size as usize];
        metadata.write_to_buf(&mut bytes).unwrap();
        std::fs::write(dir.path().join("metadata"), bytes).unwrap();

        std::fs::write(dir.path().join("disk"), vec![0; metadata.stripe_size() * 2]).unwrap();

        // Port zero cannot serve either source.
        for source in [
            r#"
type = "remote"
address = "127.0.0.1:0"
connections = 1
connect_timeout_ms = 100
operation_attempt_timeout_ms = 100
"#,
            r#"
type = "archive"
storage = "s3"
bucket = "unavailable"
region = "us-east-1"
endpoint = "http://127.0.0.1:0"
access_key_id.ref = "test-key"
secret_access_key.ref = "test-key"
connections = 1
connect_timeout_ms = 100
operation_attempt_timeout_ms = 100
max_attempts = 1
"#,
        ] {
            let config_path = dir.path().join("config.toml");
            std::fs::write(
                &config_path,
                format!(
                    r#"
[device]
data_path = "disk"
metadata_path = "metadata"
[tuning]
io_engine = "sync"
[danger_zone]
enabled = true
allow_unencrypted_disk = true
allow_unencrypted_connection = true
allow_inline_plaintext_secrets = true
[secrets.test-key]
source.inline = "test-credentials"
[stripe_source]
{source}
"#
                ),
            )
            .unwrap();
            let config = v2::Config::load(&config_path).unwrap();
            run_backend_loop(&config, "test-backend", false, |_| Ok(())).unwrap();
        }
    }

    #[test]
    fn ensure_metadata_file_creates_with_mode_0600() {
        let dir = tempfile::tempdir().unwrap();
        let metadata_path = dir.path().join("metadata.bin");

        ensure_metadata_file(&metadata_path, SECTOR_SIZE).unwrap();

        assert!(metadata_path.exists());
        let mode = std::fs::metadata(&metadata_path)
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o600);
        assert_eq!(
            std::fs::metadata(&metadata_path).unwrap().len(),
            whole_sectors(&metadata_path, SECTOR_SIZE as u64)
        );
    }

    #[test]
    fn ensure_metadata_file_fixes_existing_mode() {
        let dir = tempfile::tempdir().unwrap();
        let metadata_path = dir.path().join("metadata.bin");
        std::fs::write(&metadata_path, []).unwrap();
        std::fs::set_permissions(&metadata_path, std::fs::Permissions::from_mode(0o644)).unwrap();

        ensure_metadata_file(&metadata_path, SECTOR_SIZE * 4).unwrap();

        let mode = std::fs::metadata(&metadata_path)
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o600);
        assert_eq!(
            std::fs::metadata(&metadata_path).unwrap().len(),
            whole_sectors(&metadata_path, (SECTOR_SIZE * 4) as u64)
        );
    }

    #[test]
    fn ensure_metadata_file_clears_special_mode_bits() {
        let dir = tempfile::tempdir().unwrap();
        let metadata_path = dir.path().join("metadata.bin");
        std::fs::write(&metadata_path, []).unwrap();
        std::fs::set_permissions(&metadata_path, std::fs::Permissions::from_mode(0o4600)).unwrap();

        ensure_metadata_file(&metadata_path, SECTOR_SIZE * 6).unwrap();

        let mode = std::fs::metadata(&metadata_path)
            .unwrap()
            .permissions()
            .mode()
            & 0o7777;
        assert_eq!(mode, 0o600);
        assert_eq!(
            std::fs::metadata(&metadata_path).unwrap().len(),
            whole_sectors(&metadata_path, (SECTOR_SIZE * 6) as u64)
        );
    }

    #[test]
    fn ensure_metadata_file_rejects_symlink_path() {
        let dir = tempfile::tempdir().unwrap();
        let target_path = dir.path().join("target.bin");
        let metadata_path = dir.path().join("metadata.bin");
        std::fs::write(&target_path, []).unwrap();
        symlink(&target_path, &metadata_path).unwrap();

        let result = ensure_metadata_file(&metadata_path, SECTOR_SIZE);
        assert!(result.is_err());
    }

    #[test]
    fn ensure_metadata_file_expands_existing_file_when_too_small() {
        let dir = tempfile::tempdir().unwrap();
        let metadata_path = dir.path().join("metadata.bin");
        std::fs::write(&metadata_path, [0u8; 1]).unwrap();

        ensure_metadata_file(&metadata_path, SECTOR_SIZE * 3).unwrap();

        assert_eq!(
            std::fs::metadata(&metadata_path).unwrap().len(),
            whole_sectors(&metadata_path, (SECTOR_SIZE * 3) as u64)
        );
    }

    fn build_test_bgworker_config() -> (BgWorkerConfig, Sender<BgWorkerRequest>) {
        let stripe_sector_count_shift = 11;
        let target_dev = TestBlockDevice::new(1024 * 1024);
        let metadata_dev = TestBlockDevice::new(1024 * 1024);
        let metadata = UbiMetadata::new(stripe_sector_count_shift, 16, 0);
        metadata.save_to_bdev(&metadata_dev).unwrap();
        let loaded_metadata = UbiMetadata::load_from_bdev(&metadata_dev).unwrap();
        let shared_state = SharedMetadataState::new(&loaded_metadata);
        let stripe_source_builder = Box::new(StripeSourceBuilder::new(
            test_config(Path::new("/tmp/ubiblk-test-disk"), None, None),
            shared_state.stripe_sector_count(),
            loaded_metadata.has_fetched_all_stripes(),
        ));
        let (sender, receiver) = channel();

        (
            BgWorkerConfig {
                target_dev: Box::new(target_dev),
                stripe_source_builder,
                metadata_dev: Box::new(metadata_dev),
                alignment: 4096,
                autofetch: false,
                disposable_volume_optimizations: false,
                fetch_retry: FetchRetryConfig::default(),
                shared_state,
                receiver,
            },
            sender,
        )
    }

    #[test]
    fn run_bgworker_handles_shutdown_request() {
        let (config, sender) = build_test_bgworker_config();
        sender.send(BgWorkerRequest::Shutdown).unwrap();
        let mut worker = BackendEnv::build_bgworker(config).unwrap();
        worker.run();
    }

    #[test]
    fn spawn_bgworker_thread_runs_and_joins() {
        let (config, sender) = build_test_bgworker_config();
        let (startup_sender, startup_receiver) = channel();
        let handle = BackendEnv::spawn_bgworker_thread(config, startup_sender).unwrap();
        startup_receiver.recv().unwrap().unwrap();
        sender.send(BgWorkerRequest::Shutdown).unwrap();
        handle.join().unwrap();
    }

    #[test]
    fn run_backend_loop_invokes_backend_once() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let config = test_config(disk_file.path(), None, None);

        let call_count = Arc::new(AtomicUsize::new(0));
        let call_count_handle = call_count.clone();
        run_backend_loop(&config, "test-backend", false, |_| {
            call_count_handle.fetch_add(1, Ordering::SeqCst);
            Ok(())
        })
        .unwrap();

        assert_eq!(call_count.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn build_backend_env_with_invalid_path() {
        let config = test_config(Path::new("/non/existent/path"), None, None);

        let result = BackendEnv::build(&config);
        assert!(result.is_err());
    }

    #[test]
    fn build_backend_with_base_image() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let image_file = tempfile::NamedTempFile::new().unwrap();
        image_file.as_file().set_len(5 * 1024 * 1024).unwrap();

        let metadata_path = tempfile::NamedTempFile::new().unwrap();
        metadata_path.as_file().set_len(1024 * 1024).unwrap();

        let config = test_config(
            disk_file.path(),
            Some(metadata_path.path()),
            Some(StripeSourceConfig::Raw {
                image_path: image_file.path().to_path_buf(),
                autofetch: false,
                copy_on_read: false,
            }),
        );

        init_metadata(&config, 11).unwrap();

        let result = BackendEnv::build(&config);
        assert!(result.is_ok());
    }

    /// Issues `reads` concurrent 4 KiB reads (4 KiB-aligned, so 4K-sector
    /// devices work too) to the raw image device built with `queue_size`.
    fn concurrent_image_reads(queue_size: usize, reads: usize) -> Vec<(usize, bool)> {
        let image_file = tempfile::NamedTempFile::new().unwrap();
        image_file.as_file().set_len(1024 * 1024).unwrap();
        let mut config = test_config(
            Path::new("/unused"),
            None,
            Some(StripeSourceConfig::Raw {
                image_path: image_file.path().to_path_buf(),
                autofetch: false,
                copy_on_read: false,
            }),
        );
        config.tuning.queue_size = queue_size;

        let image = build_raw_image_device(&config).unwrap().unwrap();
        let mut chan = image.create_channel().unwrap();
        const BLOCK_SECTORS: u32 = 8;
        // Buffers live until every read completes.
        let bufs: Vec<_> = (0..reads)
            .map(|_| crate::block_device::shared_buffer(BLOCK_SECTORS as usize * SECTOR_SIZE))
            .collect();
        for (id, buf) in bufs.iter().enumerate() {
            chan.add_read(
                id as u64 * BLOCK_SECTORS as u64,
                BLOCK_SECTORS,
                buf.clone(),
                id,
            );
        }
        chan.submit().unwrap();
        let mut results = Vec::new();
        while results.len() < reads {
            results.extend(chan.poll());
        }
        results
    }

    #[test]
    fn raw_image_device_takes_a_full_queue_of_reads() {
        let results = concurrent_image_reads(256, 256);
        assert!(results.iter().all(|&(_, ok)| ok));
    }

    /// The stripe fetcher shares this device and keeps its own reads in
    /// flight, so a small frontend queue must not shrink it.
    #[test]
    fn raw_image_device_keeps_64_entries_for_small_queues() {
        let results = concurrent_image_reads(1, 64);
        assert!(results.iter().all(|&(_, ok)| ok));
    }

    #[test]
    fn run_backend_loop_fails_when_bgworker_fails_to_start() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(1024 * 1024).unwrap();

        let image_file = tempfile::NamedTempFile::new().unwrap();
        image_file.as_file().set_len(4 * 1024 * 1024).unwrap();

        let metadata_path = tempfile::NamedTempFile::new().unwrap();
        metadata_path.as_file().set_len(1024 * 1024).unwrap();

        let config = test_config(
            disk_file.path(),
            Some(metadata_path.path()),
            Some(StripeSourceConfig::Raw {
                image_path: image_file.path().to_path_buf(),
                autofetch: false,
                copy_on_read: true,
            }),
        );

        init_metadata(&config, 11).unwrap();

        let call_count = Arc::new(AtomicUsize::new(0));
        let call_count_handle = call_count.clone();
        let result = run_backend_loop(&config, "test-backend", false, |_| {
            call_count_handle.fetch_add(1, Ordering::SeqCst);
            Ok(())
        });

        assert!(result.is_err());
        let err = result.err().unwrap().to_string();
        assert!(err.contains("Failed to run bgworker thread"));
        assert!(err.contains("Failed to build bgworker"));
        assert!(err.contains("Source stripe count 4 exceeds metadata stripe count 1"));

        assert_eq!(call_count.load(Ordering::SeqCst), 0);
    }

    #[test]
    fn init_metadata_without_stripe_source() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let metadata_file = tempfile::NamedTempFile::new().unwrap();
        metadata_file.as_file().set_len(1024 * 1024).unwrap();

        let config = test_config(disk_file.path(), Some(metadata_file.path()), None);
        init_metadata(&config, 11).unwrap();
    }

    /// Reads and writes through the whole stack over real files, in sectors
    /// of whatever size their device has.
    #[test]
    fn backend_serves_io_in_the_sectors_of_the_disk() {
        use crate::block_device::{shared_buffer, wait_for_completion};
        use std::time::Duration;

        let dir = tempfile::tempdir().unwrap();
        let (disk, image, metadata) = (
            dir.path().join("disk"),
            dir.path().join("image"),
            dir.path().join("metadata"),
        );
        let stripe_size = 1024 * 1024;
        let image_bytes: Vec<u8> = (0..2 * stripe_size).map(|i| (i / 4096) as u8).collect();
        std::fs::write(&image, &image_bytes).unwrap();
        std::fs::write(&disk, vec![0; 4 * stripe_size]).unwrap();

        let config = test_config(
            &disk,
            Some(&metadata),
            Some(StripeSourceConfig::Raw {
                image_path: image,
                autofetch: false,
                copy_on_read: true,
            }),
        );
        init_metadata(&config, 11).unwrap();

        let mut env = BackendEnv::build(&config).unwrap();
        env.run_bgworker_thread().unwrap();
        let bdev = env.bdev();
        let sector_size = bdev.logical_sector_size();
        let sectors = (sector_size / SECTOR_SIZE) as u32;
        assert_eq!(bdev.sector_count(), (4 * stripe_size / SECTOR_SIZE) as u64);
        let mut channel = bdev.create_channel().unwrap();
        let timeout = Duration::from_secs(10);

        // The last sector of stripe 1 comes from the image.
        let sector = ((2 * stripe_size - sector_size) / SECTOR_SIZE) as u64;
        let buf = shared_buffer(sector_size);
        channel.add_read(sector, sectors, buf.clone(), 1);
        channel.submit().unwrap();
        wait_for_completion(channel.as_mut(), 1, timeout).unwrap();
        assert_eq!(
            buf.borrow().as_slice(),
            &image_bytes[2 * stripe_size - sector_size..]
        );

        // Overwrite it and the first sector of stripe 2, past the image.
        let buf = shared_buffer(2 * sector_size);
        buf.borrow_mut().as_mut_slice().fill(0x5a);
        channel.add_write(sector, 2 * sectors, buf.clone(), 2);
        channel.submit().unwrap();
        wait_for_completion(channel.as_mut(), 2, timeout).unwrap();
        channel.add_flush(3);
        channel.submit().unwrap();
        wait_for_completion(channel.as_mut(), 3, timeout).unwrap();
        drop(channel);
        drop(env);

        let mut expected = vec![0; 4 * stripe_size];
        expected[stripe_size..2 * stripe_size].copy_from_slice(&image_bytes[stripe_size..]);
        expected[2 * stripe_size - sector_size..2 * stripe_size + sector_size].fill(0x5a);
        assert!(std::fs::read(&disk).unwrap() == expected);

        let stored = UbiMetadata::from_bytes(&std::fs::read(&metadata).unwrap()).unwrap();
        let fetched = block_device::metadata_flags::FETCHED;
        assert_eq!(stored.sector_size(), sector_size);
        assert_eq!(stored.stripe_headers[0] & fetched, 0);
        assert_ne!(stored.stripe_headers[1] & fetched, 0);
    }

    #[test]
    fn init_metadata_records_the_sector_size_of_the_disk() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();
        let metadata_file = tempfile::NamedTempFile::new().unwrap();

        let config = test_config(disk_file.path(), Some(metadata_file.path()), None);
        init_metadata(&config, 11).unwrap();

        let disk = build_block_device(disk_file.path(), &config, false).unwrap();
        let metadata =
            UbiMetadata::from_bytes(&std::fs::read(metadata_file.path()).unwrap()).unwrap();
        assert_ne!(metadata.sector_size_shift, 0);
        assert_eq!(metadata.sector_size(), disk.logical_sector_size());
        BackendEnv::build(&config).unwrap();
    }

    #[test]
    fn backend_refuses_metadata_for_another_sector_size() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();
        let metadata_file = tempfile::NamedTempFile::new().unwrap();

        let config = test_config(disk_file.path(), Some(metadata_file.path()), None);
        init_metadata(&config, 11).unwrap();

        let mut bytes = std::fs::read(metadata_file.path()).unwrap();
        let metadata = UbiMetadata::from_bytes(&bytes).unwrap();
        let other_sector_size = if metadata.sector_size() == 512 {
            4096
        } else {
            512
        };
        metadata
            .with_sector_size(other_sector_size)
            .unwrap()
            .write_to_buf(&mut bytes)
            .unwrap();
        std::fs::write(metadata_file.path(), bytes).unwrap();

        let err = BackendEnv::build(&config).err().unwrap().to_string();
        assert!(
            err.contains(&format!(
                "Metadata was initialized for {other_sector_size}-byte sectors"
            )),
            "unexpected error: {err}"
        );
    }

    /// Metadata that predates the recorded sector size is for 512 bytes.
    #[test]
    fn metadata_without_a_sector_size_only_fits_512_byte_sectors() {
        let build = |sector_size: usize| {
            let config = test_config(Path::new("disk"), Some(Path::new("metadata")), None);
            let disk = TestBlockDevice::new(1024 * 1024).with_logical_sector_size(sector_size);
            let metadata_dev = TestBlockDevice::new(1024 * 1024);
            let metadata = UbiMetadata::new(11, 1, 0);
            assert_eq!(metadata.sector_size_shift, 0);
            metadata.save_to_bdev(&metadata_dev).unwrap();
            BackendEnv::build_with_bgworker(Box::new(disk), Box::new(metadata_dev), &config, 4096)
        };

        assert!(build(512).is_ok());
        let err = build(4096).err().unwrap().to_string();
        assert!(
            err.contains("Metadata was initialized for 512-byte sectors"),
            "unexpected error: {err}"
        );
    }

    /// Serve `metadata`, recording `sector_size`, on a local port.
    fn serve_remote_metadata(sector_size: usize) -> String {
        use crate::stripe_server::StripeServer;

        let metadata = UbiMetadata::new(11, 4, 4)
            .with_sector_size(sector_size)
            .unwrap();
        let device = Arc::new(TestBlockDevice::new(4 * 1024 * 1024));
        let server = Arc::new(StripeServer::new(device, Arc::from(metadata), None));
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap().to_string();
        std::thread::spawn(move || {
            for stream in listener.incoming() {
                let server = Arc::clone(&server);
                std::thread::spawn(move || {
                    let stream: crate::stripe_server::DynStream = Box::new(stream.unwrap());
                    server.start_session(stream).unwrap().handle_requests();
                });
            }
        });
        address
    }

    fn remote_config(disk: &Path, metadata: &Path, address: String) -> v2::Config {
        test_config(
            disk,
            Some(metadata),
            Some(StripeSourceConfig::Remote(
                v2::stripe_source::RemoteStripeConfig {
                    address,
                    psk: None,
                    autofetch: false,
                    connect_timeout_ms: 5_000,
                    operation_attempt_timeout_ms: 5_000,
                    connections: 1,
                },
            )),
        )
    }

    #[test]
    fn init_metadata_refuses_a_remote_source_with_other_sectors() {
        let dir = tempfile::tempdir().unwrap();
        let disk = dir.path().join("disk");
        std::fs::write(&disk, vec![0; 4 * 1024 * 1024]).unwrap();
        let disk_sector_size = block_device::detect_sector_size(&disk).unwrap();
        let other_sector_size = if disk_sector_size == 512 { 4096 } else { 512 };

        let config = remote_config(
            &disk,
            &dir.path().join("metadata"),
            serve_remote_metadata(other_sector_size),
        );
        let err = init_metadata(&config, 11).unwrap_err().to_string();
        assert!(
            err.contains(&format!(
                "Stripe source has {other_sector_size}-byte sectors"
            )),
            "unexpected error: {err}"
        );

        let config = remote_config(
            &disk,
            &dir.path().join("metadata"),
            serve_remote_metadata(disk_sector_size),
        );
        init_metadata(&config, 11).unwrap();
        let stored =
            UbiMetadata::from_bytes(&std::fs::read(dir.path().join("metadata")).unwrap()).unwrap();
        assert_eq!(stored.sector_size(), disk_sector_size);
    }

    #[test]
    fn a_stripe_source_must_have_the_sectors_of_the_disk() {
        struct Source(Option<usize>);
        impl StripeSource for Source {
            fn request(&mut self, _: usize, _: block_device::SharedBuffer) -> Result<()> {
                Ok(())
            }
            fn poll(&mut self) -> Vec<(usize, bool)> {
                Vec::new()
            }
            fn busy(&self) -> bool {
                false
            }
            fn sector_count(&self) -> u64 {
                0
            }
            fn has_stripe(&self, _: usize) -> bool {
                false
            }
            fn sector_size(&self) -> Option<usize> {
                self.0
            }
        }
        let check = |source: Option<usize>, disk: usize| {
            ensure_source_sector_size(
                &Source(source),
                &TestBlockDevice::new(8192).with_logical_sector_size(disk),
            )
        };

        let err = check(Some(4096), 512).unwrap_err().to_string();
        assert!(err.contains("Stripe source has 4096-byte sectors, but the disk has 512-byte"));
        let err = check(Some(512), 4096).unwrap_err().to_string();
        assert!(err.contains("Stripe source has 512-byte sectors, but the disk has 4096-byte"));
        check(Some(4096), 4096).unwrap();
        check(Some(512), 512).unwrap();
        check(None, 4096).unwrap();
    }

    #[test]
    fn the_disk_must_have_the_configured_sector_size() {
        let check = |configured: Option<usize>, disk: usize| {
            let mut config = test_config(Path::new("disk"), None, None);
            config.device.sector_size = configured.unwrap_or(512);
            ensure_disk_sector_size(
                &config,
                &TestBlockDevice::new(8192).with_logical_sector_size(disk),
            )
        };

        // A v0.6.0 volume on 4 KiB storage, with the default.
        let err = check(None, 4096).unwrap_err().to_string();
        assert!(
            err.contains("device.sector_size is 512, but disk has 4096-byte sectors"),
            "{err}"
        );
        check(None, 512).unwrap();
        check(Some(4096), 4096).unwrap();
        let err = check(Some(4096), 512).unwrap_err().to_string();
        assert!(
            err.contains("device.sector_size is 4096, but disk has 512-byte sectors"),
            "{err}"
        );
    }

    #[test]
    #[ignore = "attaches a loop device, which needs root"]
    fn a_512_byte_sector_image_is_refused_on_4096_byte_storage() {
        let dir = tempfile::tempdir().unwrap();
        let image = dir.path().join("image");
        // A v0.6.0 disk: an MBR whose partition starts at LBA 2048, which is
        // byte 1 MiB in 512-byte sectors and byte 8 MiB in 4096-byte ones.
        let mut bytes = vec![0u8; 16 * 1024 * 1024];
        bytes[446 + 4] = 0x83;
        bytes[446 + 8..446 + 12].copy_from_slice(&2048u32.to_le_bytes());
        bytes[446 + 12..446 + 16].copy_from_slice(&4096u32.to_le_bytes());
        bytes[510..512].copy_from_slice(&[0x55, 0xaa]);
        bytes[1024 * 1024..1024 * 1024 + 4].copy_from_slice(b"PART");
        std::fs::write(&image, &bytes).unwrap();
        let disk = LoopDevice::attach(&image, &["--sector-size", "4096"]);
        assert_eq!(block_device::detect_sector_size(&disk.0).unwrap(), 4096);

        let mut config = test_config(&disk.0, None, None);
        config.device.sector_size = 512;
        for frontend in ["vhost-user-blk", "ublk"] {
            let mut served = false;
            let err = run_backend_loop(&config, frontend, false, |_| {
                served = true;
                Ok(())
            })
            .unwrap_err()
            .to_string();
            assert!(
                err.contains("device.sector_size is 512, but") && err.contains("4096-byte sectors"),
                "{err}"
            );
            assert!(!served);
        }
        drop(disk);
        assert!(std::fs::read(&image).unwrap() == bytes);

        // Accepted once the configuration says the guest expects 4 KiB.
        let disk = LoopDevice::attach(&image, &["--sector-size", "4096"]);
        config.device.data_path = disk.0.clone();
        config.device.sector_size = 4096;
        let env = BackendEnv::build(&config).unwrap();
        assert_eq!(env.bdev().logical_sector_size(), 4096);
    }

    #[test]
    fn init_metadata_fails_without_metadata_path() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let config = test_config(disk_file.path(), None, None);
        let result = init_metadata(&config, 11);
        assert!(result.is_err());
        assert!(result.unwrap_err().to_string().contains("metadata_path"));
    }

    #[test]
    fn build_block_device_with_encryption() {
        use crate::config::v2::secrets::{
            resolve_secrets, SecretDef, SecretEncoding, SecretRef, SecretSource,
        };
        use std::collections::HashMap;

        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        // Create a 64-byte XTS key (2x32 bytes) as base64-encoded inline secret
        use base64::Engine;
        let xts_key_b64 = base64::engine::general_purpose::STANDARD.encode([0x42u8; 64]);
        let secret_defs = HashMap::from([(
            "xts-key".to_string(),
            SecretDef {
                source: SecretSource::Inline(xts_key_b64),
                encrypted_by: None,
                encoding: SecretEncoding::Base64,
            },
        )]);
        let danger_zone = v2::DangerZone {
            enabled: true,
            allow_unencrypted_disk: true,
            allow_inline_plaintext_secrets: true,
            allow_secret_over_regular_file: true,
            allow_unencrypted_connection: true,
            allow_env_secrets: false,
            allow_disposable_volume_optimizations: false,
        };
        let secrets = resolve_secrets(&secret_defs, &danger_zone).unwrap();

        let mut config = test_config(disk_file.path(), None, None);
        config.encryption = Some(v2::EncryptionSection {
            xts_key: SecretRef::Ref("xts-key".to_string()),
        });
        config.secrets = secrets;

        let result = build_block_device(disk_file.path(), &config, false);
        assert!(
            result.is_ok(),
            "build_block_device failed: {:?}",
            result.err().map(|e| e.to_string())
        );
    }

    #[test]
    fn build_block_device_with_encryption_missing_secret() {
        use crate::config::v2::secrets::SecretRef;

        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let mut config = test_config(disk_file.path(), None, None);
        config.encryption = Some(v2::EncryptionSection {
            xts_key: SecretRef::Ref("missing-key".to_string()),
        });

        let result = build_block_device(disk_file.path(), &config, false);
        assert!(result.is_err());
        let err = format!("{}", result.err().unwrap());
        assert!(err.contains("missing"));
    }

    #[test]
    fn run_backend_loop_with_rpc_socket() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let rpc_dir = tempfile::tempdir().unwrap();
        let rpc_path = rpc_dir.path().join("test.sock");

        let mut config = test_config(disk_file.path(), None, None);
        config.device.rpc_socket = Some(rpc_path);

        let call_count = Arc::new(AtomicUsize::new(0));
        let call_count_handle = call_count.clone();
        run_backend_loop(&config, "test-backend", false, |_| {
            call_count_handle.fetch_add(1, Ordering::SeqCst);
            Ok(())
        })
        .unwrap();

        assert_eq!(call_count.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn status_reporter_returns_none_without_metadata() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let config = test_config(disk_file.path(), None, None);
        let env = BackendEnv::build(&config).unwrap();
        assert!(env.status_reporter().is_none());
    }

    #[test]
    fn ensure_metadata_file_rejects_non_regular_file() {
        // /dev/null can be opened read+write but is not a regular file
        let result = ensure_metadata_file(Path::new("/dev/null"), SECTOR_SIZE);
        assert!(result.is_err());
        let err = format!("{}", result.err().unwrap());
        assert!(
            err.contains("not a regular file"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn ensure_metadata_file_preserves_size_when_already_large_enough() {
        let dir = tempfile::tempdir().unwrap();
        let metadata_path = dir.path().join("metadata.bin");
        // Create file larger than minimum
        std::fs::write(&metadata_path, vec![0u8; SECTOR_SIZE * 8]).unwrap();
        std::fs::set_permissions(&metadata_path, std::fs::Permissions::from_mode(0o600)).unwrap();

        ensure_metadata_file(&metadata_path, SECTOR_SIZE).unwrap();

        // Size should NOT have been truncated
        assert_eq!(
            std::fs::metadata(&metadata_path).unwrap().len(),
            whole_sectors(&metadata_path, (SECTOR_SIZE * 8) as u64)
        );
    }

    #[test]
    fn stop_bgworker_on_env_without_bgworker() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let config = test_config(disk_file.path(), None, None);
        let mut env = BackendEnv::build(&config).unwrap();
        // Should not panic when there is no bgworker
        env.stop_bgworker_thread();
    }

    #[test]
    fn run_bgworker_thread_noop_without_config() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let config = test_config(disk_file.path(), None, None);
        let mut env = BackendEnv::build(&config).unwrap();
        // No bgworker_config, so this is a no-op
        env.run_bgworker_thread().unwrap();
    }

    #[test]
    fn disposable_volume_optimizations_drop_o_sync() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();
        let disk_path = disk_file.path().canonicalize().unwrap();

        let open_flags = |config: &v2::Config| {
            let device = build_block_device(&disk_path, config, false).unwrap();
            let _channel = device.create_channel().unwrap();
            let mut flags = 0;
            for entry in std::fs::read_dir("/proc/self/fd").unwrap() {
                let entry = entry.unwrap();
                if std::fs::read_link(entry.path()).ok().as_deref() != Some(disk_path.as_path()) {
                    continue;
                }
                let fd = entry.file_name().into_string().unwrap();
                let fdinfo = std::fs::read_to_string(format!("/proc/self/fdinfo/{fd}")).unwrap();
                let fd_flags = fdinfo
                    .lines()
                    .find_map(|line| line.strip_prefix("flags:"))
                    .unwrap();
                flags |= i32::from_str_radix(fd_flags.trim(), 8).unwrap();
            }
            flags
        };

        let mut config = test_config(&disk_path, None, None);
        config.tuning.write_through = true;
        assert_eq!(open_flags(&config) & libc::O_SYNC, libc::O_SYNC);

        config.danger_zone.allow_disposable_volume_optimizations = true;
        let flags = open_flags(&config);
        assert_eq!(flags & libc::O_SYNC, 0);
        assert_ne!(flags & libc::O_DIRECT, 0);

        config.tuning.direct_io = false;
        assert_eq!(open_flags(&config) & libc::O_DIRECT, 0);
    }

    #[test]
    fn buffered_disks_report_the_sector_size_of_the_device_under_them() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();
        let disk_path = disk_file.path().canonicalize().unwrap();
        let expected = crate::block_device::detect_sector_size(&disk_path).unwrap();

        for io_engine in [v2::tuning::IoEngine::IoUring, v2::tuning::IoEngine::Sync] {
            let mut config = test_config(&disk_path, None, None);
            config.danger_zone.allow_disposable_volume_optimizations = true;
            config.tuning.direct_io = false;
            config.tuning.io_engine = io_engine;
            let device = build_block_device(&disk_path, &config, false).unwrap();
            assert_eq!(device.logical_sector_size(), expected);
        }
    }

    #[test]
    fn create_io_engine_sync() {
        let disk_file = tempfile::NamedTempFile::new().unwrap();
        disk_file.as_file().set_len(10 * 1024 * 1024).unwrap();

        let result = create_io_engine_device(
            v2::tuning::IoEngine::Sync,
            disk_file.path().to_path_buf(),
            128,
            false,
            true,
            true,
        );
        assert!(result.is_ok());
    }
}
