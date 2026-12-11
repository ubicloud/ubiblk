"""S3 integration test cases, in Python.

Archives a ubiblk device to the S3 endpoint in the environment and reads it
back, injecting faults through the r2proxy admin API. Normally run via
run_all.py (the launcher), which starts r2proxy and points these variables at
it. It reads (all set by that launcher):

    S3_INTEGRATION_TESTS_ENDPOINT      S3 data-plane URL (the proxy)
    S3_INTEGRATION_TESTS_BUCKET        bucket name
    S3_INTEGRATION_TESTS_ACCESS_KEY_ID / _SECRET_ACCESS_KEY   (read by `archive`)
    S3_INTEGRATION_TESTS_REGION        optional, default "auto"
    S3_INTEGRATION_TESTS_ADMIN         r2proxy admin API URL
    S3_INTEGRATION_TESTS_ADMIN_TOKEN   r2proxy admin token
    S3_INTEGRATION_TESTS_PREFIX        base key prefix for the run

Binaries default to target/debug; override with ARCHIVE_BIN / EXPORT_BIN.
``Cases().run()`` returns a non-zero exit code if any case fails.
"""

import datetime
import json
import os
import pathlib
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "common"))

from util import http, r, toml_dump
from harness import Suite

ROOT = pathlib.Path(__file__).resolve().parents[2]
BIN_DIR = ROOT / "target" / "debug"
ARCHIVE = os.environ.get("ARCHIVE_BIN", str(BIN_DIR / "archive"))
EXPORT = os.environ.get("EXPORT_BIN", str(BIN_DIR / "export-archive"))
INIT_METADATA = str(BIN_DIR / "init-metadata")
VHOST_BACKEND = os.environ.get("VHOST_BACKEND_BIN", str(BIN_DIR / "vhost-backend"))

DEVICE_MB = 4  # with 128K stripes -> 32 stripes (32 data objects)
STRIPE_SIZE = "128K"
STRIPE_SECTOR_COUNT_SHIFT = 8  # 128K stripes
STRIPE_COUNT = DEVICE_MB * 1024 // 128
ARCHIVE_KEK = "0123456789abcdef0123456789abcdef"
# What the S3 client's "streaming error" is caused by when r2proxy drops the
# connection in the middle of a body.
BODY_ERROR_CAUSE = "streaming error: error reading a body from connection"
# Part of what the backend logs for a stripe that ran out of retries.
GAVE_UP = "failed after"


class Cases(Suite):
    def __init__(self):
        super().__init__()
        env = os.environ
        self.endpoint = env["S3_INTEGRATION_TESTS_ENDPOINT"]
        self.bucket = env["S3_INTEGRATION_TESTS_BUCKET"]
        self.region = env.get("S3_INTEGRATION_TESTS_REGION", "auto")
        self.admin = env["S3_INTEGRATION_TESTS_ADMIN"]
        self.token = env["S3_INTEGRATION_TESTS_ADMIN_TOKEN"]
        self.prefix = env.get("S3_INTEGRATION_TESTS_PREFIX", "")
        # Work on a real filesystem: the binaries open image files with O_DIRECT,
        # which tmpfs (/tmp on many systems) rejects. target/ is on the repo's fs.
        self.work = pathlib.Path(tempfile.mkdtemp(prefix="s3-it-", dir=str(ROOT / "target")))

    def store_prefix(self, tag):
        return f"{self.prefix}{self.uid(tag)}"

    # --- device fixture (built once, reused with a fresh prefix per case) -----

    def setup(self):
        """Reuse the project's own initializer to write config.toml, disk.raw,
        and the metadata, with a random image as the raw stripe source. This
        keeps the device-config format in sync with real usage."""
        (self.work / "base.raw").write_bytes(os.urandom(DEVICE_MB * 1024 * 1024))
        # ubiblk-init shells out to init-metadata by name; make our build findable.
        env = {**os.environ, "PATH": str(BIN_DIR) + os.pathsep + os.environ["PATH"]}
        r(
            "python3", str(ROOT / "scripts" / "ubiblk-init"),
            "--size", f"{DEVICE_MB}M", "--dir", str(self.work),
            "--base", str(self.work / "base.raw"), "--stripe-size", STRIPE_SIZE,
            "--io-engine", "io_uring", "--force",
            env=env,
        )

    # --- config + archive/export drivers -------------------------------------

    def write_store_config(self, section, prefix, retry=None):
        """Write an S3 store config. ``section`` is "target" (archive) or
        "archive" (export). ``retry`` is None or ``(min_delay_ms, jitter_ms)``."""
        tables = [
            (section, {
                "storage": "s3",
                "bucket": self.bucket,
                "prefix": prefix,
                "region": self.region,
                "endpoint": self.endpoint,
                "connections": 4,
                "max_attempts": 3,
                "access_key_id.ref": "ak",
                "secret_access_key.ref": "sk",
                "archive_kek.ref": "kek",
            }),
        ]
        if retry is not None:
            min_ms, jitter_ms = retry
            tables.append((f"{section}.rate_limited_retry",
                           {"enabled": True, "min_delay_ms": min_ms, "jitter_ms": jitter_ms}))
        tables += [
            ("secrets.ak", {"source.env": "S3_INTEGRATION_TESTS_ACCESS_KEY_ID"}),
            ("secrets.sk", {"source.env": "S3_INTEGRATION_TESTS_SECRET_ACCESS_KEY"}),
            ("secrets.kek", {"source.inline": ARCHIVE_KEK}),
            ("danger_zone", {
                "enabled": True,
                "allow_env_secrets": True,
                "allow_inline_plaintext_secrets": True,
            }),
        ]
        path = self.work / f"{section}-{self.uid('cfg')}.toml"
        path.write_text(toml_dump(tables))
        return str(path)

    def _timed(self, *command):
        """Run a command, returning (ok, elapsed_seconds)."""
        start = time.monotonic()
        p = subprocess.run(command, capture_output=True, text=True)
        return p.returncode == 0, time.monotonic() - start

    def archive(self, prefix, retry=None, extra=()):
        cfg = self.write_store_config("target", prefix, retry)
        return self._timed(ARCHIVE, "-f", str(self.work / "config.toml"), "--target-config", cfg, *extra)

    def export(self, prefix):
        cfg = self.write_store_config("archive", prefix)
        out = self.work / f"export-{self.uid('raw')}.raw"
        ok, _ = self._timed(EXPORT, "--source", cfg, "--target", str(out))
        return ok, out

    def roundtrip(self, name, prefix, extra=()):
        """Archive to ``prefix``, export it back, and assert bytes match."""
        ok, _ = self.archive(prefix, extra=extra)
        if not ok:
            self.notok(name, "archive failed")
            return False
        ok, out = self.export(prefix)
        if not ok:
            self.notok(name, "export failed")
            return False
        if out.read_bytes() != (self.work / "base.raw").read_bytes():
            self.notok(name, "exported bytes differ from source")
            return False
        self.ok(name)
        return True

    # --- lazily fetched device (vhost-backend with an archive stripe source) ---

    def lazy_device(self, prefix, fetch_retry=None):
        """Start a backend whose disk is fetched in the background from the
        archive at ``prefix``. No guest connects to it: the background fetch
        runs regardless, and is observed through the backend's RPC socket.
        ``fetch_retry`` is its ``[tuning.fetch_retry]`` section."""
        return LazyDevice(self, prefix, fetch_retry)

    # --- r2proxy fault injection (persistent rules) --------------------------

    def inject_rule(self, rule):
        body = http("POST", f"{self.admin}/api/rules", token=self.token, body=rule)
        try:
            stored = json.loads(body)
        except json.JSONDecodeError:
            stored = None
        if not isinstance(stored, dict) or "id" not in stored:
            raise RuntimeError(f"failed to inject rule {rule}: {body}")

    def clear_rules(self):
        http("DELETE", f"{self.admin}/api/rules", token=self.token)

    # --- cases ---------------------------------------------------------------

    def case_roundtrip_plain(self):
        self.clear_rules()
        self.roundtrip("archive_export_roundtrip_plain", self.store_prefix("plain"))

    def case_roundtrip_encrypted_zstd(self):
        self.roundtrip(
            "archive_export_roundtrip_encrypted_zstd",
            self.store_prefix("enc-zstd"),
            extra=["--encrypt", "--compression", "zstd", "--zstd-level", "1"],
        )

    def case_rate_limited_retry_429(self):
        # A 429 isn't retried by default, so the default run fails fast;
        # rate_limited_retry does two 3s retries, ~6s slower. Require +4s margin.
        self.clear_rules()
        self.inject_rule({"op": "PutObject", "status": 429})
        default_ok, default_s = self.archive(self.store_prefix("t429-default"))
        retry_ok, retry_s = self.archive(self.store_prefix("t429-rlr"), retry=(3000, 0))
        self.clear_rules()
        name = "rate_limited_retry_retries_429_default_does_not"
        if not default_ok and not retry_ok and retry_s >= default_s + 4:
            self.ok(name)
        else:
            self.notok(name, f"default ok={default_ok} ({default_s:.2f}s), retry ok={retry_ok} ({retry_s:.2f}s)")

    def case_transient_500_recovers(self):
        # A persistent 500 fails the archive; once cleared, a re-run round-trips.
        self.clear_rules()
        prefix = self.store_prefix("t500")
        self.inject_rule({"op": "PutObject", "status": 500})
        ok, _ = self.archive(prefix)
        if ok:
            self.notok("transient_500_fails_then_recovers", "archive unexpectedly succeeded under 500")
            return
        self.clear_rules()
        self.roundtrip("transient_500_fails_then_recovers", prefix)

    def case_transient_errors_recovered_by_retries(self):
        # Transient errors that clear within the retry budget must not fail the
        # archive. Fail PutObject with probability 0.3, capped at 2 failures per
        # object so every object still succeeds within max_attempts. Across ~34
        # objects that is a >99.99% chance of at least one retry (1 - 0.7^34),
        # while staying fast -- far cheaper than failing every object.
        self.clear_rules()
        self.inject_rule({"op": "PutObject", "status": 500, "probability": 0.3, "max_failures_per_object": 2})
        self.roundtrip("transient_errors_recovered_by_retries", self.store_prefix("retry-heal"))
        self.clear_rules()

    def case_access_denied_fails_fast(self):
        # A non-retryable 403 fails fast (not retried into a long backoff).
        self.clear_rules()
        self.inject_rule({"op": "PutObject", "status": 403, "code": "AccessDenied"})
        ok, elapsed = self.archive(self.store_prefix("t403"))
        self.clear_rules()
        name = "access_denied_fails_fast"
        if not ok and elapsed < 10:
            self.ok(name)
        else:
            self.notok(name, f"ok={ok}, elapsed={elapsed:.2f}s")

    def case_latency_round_trips(self):
        # Injected latency should not break the round-trip.
        self.clear_rules()
        self.inject_rule({"op": "*", "delay_ms": 200})
        self.roundtrip("latency_injection_still_round_trips", self.store_prefix("latency"))
        self.clear_rules()

    def case_get_object_error_fails_export(self):
        # A read-path error surfaces: archive succeeds, then a 500 on GetObject
        # fails the export.
        self.clear_rules()
        prefix = self.store_prefix("get-err")
        ok, _ = self.archive(prefix)
        if not ok:
            self.notok("get_object_error_fails_export", "archive failed")
            return
        self.inject_rule({"op": "GetObject", "status": 500})
        ok, _ = self.export(prefix)
        self.clear_rules()
        if ok:
            self.notok("get_object_error_fails_export", "export unexpectedly succeeded")
        else:
            self.ok("get_object_error_fails_export")

    def case_lazy_fetch_catches_up(self):
        # Baseline for the lazy fetch cases below: with no faults, a device
        # fetches all of its archive in the background.
        self.clear_rules()
        name = "lazy_fetch_catches_up"
        prefix = self.store_prefix("lazy")
        ok, _ = self.archive(prefix)
        if not ok:
            self.notok(name, "archive failed")
            return
        with self.lazy_device(prefix) as dev:
            stripes = dev.wait_for(lambda s: s["fetched"] == s["source"], timeout=60)
            if stripes["source"] != STRIPE_COUNT:
                self.notok(name, f"unexpected stripe counts: {stripes}")
            elif dev.disk_bytes() != (self.work / "base.raw").read_bytes():
                self.notok(name, "fetched bytes differ from source")
            else:
                self.ok(name)

    def truncate_stripe_bodies(self, prefix, max_failures_per_object=0):
        """Make downloads of the archive's stripe objects break partway
        through the body, which the S3 client reports to its caller instead of
        retrying."""
        self.inject_rule({
            "op": "GetObject",
            "key": f"{prefix}/data/*",
            "truncate_body": 1000,
            "max_failures_per_object": max_failures_per_object,
        })

    def case_lazy_fetch_gives_up_after_max_retries(self):
        # Every download keeps breaking. The backend retries each stripe 3
        # times, with a growing delay, then gives up on it.
        self.clear_rules()
        name = "lazy_fetch_gives_up_after_max_retries"
        prefix = self.store_prefix("lazy-give-up")
        ok, _ = self.archive(prefix)
        if not ok:
            self.notok(name, "archive failed")
            return
        self.truncate_stripe_bodies(prefix)
        downloads = StripeDownloads(self, prefix)

        def all_given_up(_):
            downloads.collect()
            return dev.log_text().count(GAVE_UP) >= STRIPE_COUNT

        with self.lazy_device(prefix) as dev:
            try:
                stripes = dev.wait_for(all_given_up, timeout=120)
            finally:
                self.clear_rules()
            downloads.collect()
            log = dev.log_text()
            gets = downloads.counts()
            gave_up = [log.count(f"Stripe {i} {GAVE_UP}") for i in range(STRIPE_COUNT)]
            if stripes["fetched"] != 0 or stripes["source"] != STRIPE_COUNT:
                self.notok(name, f"unexpected stripe counts: {stripes}")
            elif gets != [4] * STRIPE_COUNT:
                self.notok(name, f"expected 4 GETs of each of {STRIPE_COUNT} stripes, got {gets}")
            elif gave_up != [1] * STRIPE_COUNT:
                self.notok(name, f"expected each stripe to be given up on once, got {gave_up}")
            elif early := downloads.early_retries([0.2, 0.4, 0.8]):
                self.notok(name, f"retries came before their delay of 200, 400 and 800 ms: {early}")
            else:
                self.ok(name)

    def case_lazy_fetch_honors_retry_settings(self):
        # Every stripe's download breaks 5 times, more than the default of 3
        # retries survives. A backend configured for 6 retries catches up.
        self.clear_rules()
        name = "lazy_fetch_honors_retry_settings"
        prefix = self.store_prefix("lazy-settings")
        ok, _ = self.archive(prefix)
        if not ok:
            self.notok(name, "archive failed")
            return
        self.truncate_stripe_bodies(prefix, max_failures_per_object=5)
        fetch_retry = {
            "max_retries": 6,
            "initial_delay_ms": 20,
            "backoff_multiplier": 2,
            "max_delay_ms": 50,
        }
        downloads = StripeDownloads(self, prefix)

        def caught_up(stripes):
            downloads.collect()
            return stripes["fetched"] == stripes["source"]

        with self.lazy_device(prefix, fetch_retry) as dev:
            try:
                dev.wait_for(caught_up, timeout=120)
            finally:
                self.clear_rules()
            downloads.collect()
            gets = downloads.counts()
            if dev.disk_bytes() != (self.work / "base.raw").read_bytes():
                self.notok(name, "fetched bytes differ from source")
            elif GAVE_UP in dev.log_text():
                self.notok(name, "a stripe was given up on")
            elif gets != [6] * STRIPE_COUNT:
                self.notok(name, f"expected 6 GETs of each of {STRIPE_COUNT} stripes, got {gets}")
            elif early := downloads.early_retries([0.02, 0.04, 0.05, 0.05, 0.05]):
                self.notok(name, f"retries came before their delay of 20, 40, 50, 50 and 50 ms: {early}")
            else:
                self.ok(name)

    def case_lazy_fetch_retries_broken_downloads(self):
        # Every stripe's download breaks twice. The backend retries each one
        # after a delay and still catches up, and logs why a download failed.
        self.clear_rules()
        name = "lazy_fetch_retries_broken_downloads"
        prefix = self.store_prefix("lazy-retry")
        ok, _ = self.archive(prefix)
        if not ok:
            self.notok(name, "archive failed")
            return
        self.truncate_stripe_bodies(prefix, max_failures_per_object=2)
        with self.lazy_device(prefix) as dev:
            dev.wait_for(lambda s: s["fetched"] == s["source"], timeout=60)
            log = dev.log_text()
            self.clear_rules()
            if dev.disk_bytes() != (self.work / "base.raw").read_bytes():
                self.notok(name, "fetched bytes differ from source")
            elif "Retrying stripe" not in log:
                self.notok(name, "no download was retried")
            elif BODY_ERROR_CAUSE not in log:
                self.notok(name, "the log doesn't say why a download failed")
            else:
                self.ok(name)

    CASES = [
        case_roundtrip_plain,
        case_roundtrip_encrypted_zstd,
        case_rate_limited_retry_429,
        case_transient_500_recovers,
        case_transient_errors_recovered_by_retries,
        case_access_denied_fails_fast,
        case_latency_round_trips,
        case_get_object_error_fails_export,
        case_lazy_fetch_catches_up,
        case_lazy_fetch_retries_broken_downloads,
        case_lazy_fetch_gives_up_after_max_retries,
        case_lazy_fetch_honors_retry_settings,
    ]


class StripeDownloads:
    """The GETs of an archive's stripe objects, as r2proxy saw them."""

    def __init__(self, cases, prefix):
        self.cases = cases
        self.key_prefix = f"{prefix}/data/"
        self.seen = {}  # object key -> {when r2proxy received a request}

    def collect(self):
        """Remember the GETs r2proxy lists now. It only lists its latest 200
        requests, so call this often while requests are being made."""
        recent = http("GET", f"{self.cases.admin}/api/recent", token=self.cases.token)
        for request in json.loads(recent):
            if request["op"] == "GetObject" and request["key"].startswith(self.key_prefix):
                self.seen.setdefault(request["key"], set()).add(parse_time(request["time"]))

    def counts(self):
        """How many times each stripe object was requested, in no order."""
        return [len(times) for times in self.seen.values()]

    def early_retries(self, delays):
        """The retries that r2proxy received sooner after the request before
        them than ``delays`` allows, as ``(retry number, seconds waited)``.
        ``delays`` are the seconds the backend must wait before each retry."""
        early = []
        for times in self.seen.values():
            times = sorted(times)
            for retry, (before, after, delay) in enumerate(zip(times, times[1:], delays), 1):
                waited = (after - before).total_seconds()
                if waited < delay:
                    early.append((retry, waited))
        return early


def parse_time(text):
    """Parse a timestamp as Go's JSON encoder writes it. Its fraction can have
    up to 9 digits, more than ``fromisoformat`` takes on older Pythons."""
    match = re.fullmatch(r"(.*?)(\.\d+)?(Z|[+-]\d\d:\d\d)", text)
    date, fraction, zone = match.groups()
    fraction = (fraction or ".0")[:7]
    zone = "+00:00" if zone == "Z" else zone
    return datetime.datetime.fromisoformat(f"{date}{fraction.ljust(7, '0')}{zone}")


class LazyDevice:
    """A vhost-backend process with an archive stripe source and autofetch."""

    def __init__(self, cases, prefix, fetch_retry=None):
        self.dir = cases.work / cases.uid("lazy")
        self.dir.mkdir()
        # Unix socket paths are limited to ~108 bytes; keep them out of the
        # (possibly deep) work directory.
        self.socket_dir = pathlib.Path(tempfile.mkdtemp(prefix="s3-it-"))
        self.rpc_socket = self.socket_dir / "rpc.sock"
        self.disk = self.dir / "disk.raw"
        self.log = self.dir / "backend.log"
        self.config = self.dir / "config.toml"
        self.process = None

        with open(self.disk, "wb") as f:
            f.truncate(DEVICE_MB * 1024 * 1024)
        self.config.write_text(toml_dump([
            ("device", {
                "data_path": str(self.disk),
                "metadata_path": str(self.dir / "metadata"),
                "vhost_socket": str(self.socket_dir / "vhost.sock"),
                "rpc_socket": str(self.rpc_socket),
            }),
            ("tuning", {"io_engine": "io_uring"}),
            ("tuning.fetch_retry", fetch_retry or {}),
            ("stripe_source", {
                "type": "archive",
                "storage": "s3",
                "bucket": cases.bucket,
                "prefix": prefix,
                "region": cases.region,
                "endpoint": cases.endpoint,
                "connections": 4,
                "max_attempts": 1,
                "autofetch": True,
                "access_key_id.ref": "ak",
                "secret_access_key.ref": "sk",
                "archive_kek.ref": "kek",
            }),
            ("secrets.ak", {"source.env": "S3_INTEGRATION_TESTS_ACCESS_KEY_ID"}),
            ("secrets.sk", {"source.env": "S3_INTEGRATION_TESTS_SECRET_ACCESS_KEY"}),
            ("secrets.kek", {"source.inline": ARCHIVE_KEK}),
            ("danger_zone", {
                "enabled": True,
                "allow_env_secrets": True,
                "allow_inline_plaintext_secrets": True,
                "allow_unencrypted_disk": True,
            }),
        ]))

    def __enter__(self):
        r(INIT_METADATA, "-f", str(self.config), "-s", str(STRIPE_SECTOR_COUNT_SHIFT))
        with open(self.log, "w") as log:
            self.process = subprocess.Popen(
                [VHOST_BACKEND, "-f", str(self.config)], stdout=log, stderr=log,
                env={**os.environ, "RUST_LOG": "info"},
            )
        return self

    def __exit__(self, *_):
        self.process.terminate()
        try:
            self.process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
        shutil.rmtree(self.socket_dir, ignore_errors=True)

    def stripes(self):
        """The stripe counts of the backend's ``status`` RPC."""
        with socket.socket(socket.AF_UNIX) as sock:
            sock.settimeout(5)
            sock.connect(str(self.rpc_socket))
            sock.sendall(b'{"command": "status"}\n')
            line = sock.makefile().readline()
        return json.loads(line)["status"]["stripes"]

    def wait_for(self, condition, timeout):
        """Poll the stripe counts until ``condition`` holds for them, and
        return them. Raises if it doesn't within ``timeout`` seconds."""
        deadline = time.monotonic() + timeout
        stripes = None
        while time.monotonic() < deadline:
            if self.process.poll() is not None:
                raise RuntimeError(f"backend exited:\n{self.log_text()}")
            try:
                stripes = self.stripes()
            except OSError:
                stripes = None  # the RPC socket is not up yet
            if stripes is not None and condition(stripes):
                return stripes
            time.sleep(0.2)
        raise RuntimeError(f"timed out after {timeout}s, last stripe counts: {stripes}")

    def log_text(self):
        return self.log.read_text()

    def disk_bytes(self):
        return self.disk.read_bytes()
