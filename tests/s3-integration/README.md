# S3 integration tests

End-to-end tests that archive a ubiblk device to a **real** S3-compatible bucket
and read it back, exercising a variety of error conditions along the way. They
are written in Python and drive the `archive`, `export-archive`,
`init-metadata`, and `vhost-backend` binaries — nothing here is a Rust
`cargo test`.

Fault injection (throttles, 5xx, latency, broken downloads) is done with
[r2proxy](https://github.com/ubicloud/r2proxy), a MITM proxy placed in front of
the bucket: the launcher starts it on a loopback port, the tests point at it, and
it forwards to (and re-signs for) the real store.

## What is covered

| Case | What it checks |
|------|----------------|
| `archive_export_roundtrip_plain` | Archive a device, export it, bytes match. |
| `archive_export_roundtrip_encrypted_zstd` | Same, with `--encrypt` + zstd. |
| `rate_limited_retry_retries_429_default_does_not` | The default client drops R2's 429; `rate_limited_retry` retries it after a delay (asserted via timing). |
| `transient_500_fails_then_recovers` | A persistent 500 fails the archive; once cleared, a re-run round-trips. |
| `transient_errors_recovered_by_retries` | Errors that clear within the retry budget (fail some PutObjects, capped per object) do not fail a single archive. |
| `access_denied_fails_fast` | A non-retryable 403 fails without a long backoff. |
| `latency_injection_still_round_trips` | Injected latency does not break the round-trip. |
| `get_object_error_fails_export` | A 500 on `GetObject` fails the export. |
| `lazy_fetch_catches_up` | A backend with an archive stripe source and `autofetch` fetches the whole device in the background. |
| `lazy_fetch_retries_broken_downloads` | Stripe downloads that break partway through the body are retried until the device catches up, and the log says why they failed. |
| `lazy_fetch_gives_up_after_max_retries` | While every stripe download breaks, each stripe is retried 3 times, after 200, 400 and 800 ms, and then given up on. |
| `lazy_fetch_honors_retry_settings` | With `[tuning.fetch_retry]` set to 6 retries and short delays, a device catches up although every stripe download breaks 5 times. |

The lazy fetch cases start a `vhost-backend` with no guest attached. The
background fetch doesn't need one, and its progress is read from the `status`
RPC. How often and when each stripe object was requested is read from
r2proxy's list of recent requests.

## Files

- `run_all.py` — launcher. Starts r2proxy in front of your bucket, points the
  tests at it, runs the cases, and deletes the run's objects on exit (pass,
  fail, or cancel).
- `cases.py` — the test cases and their harness (device fixture via
  `scripts/ubiblk-init`, archive/export drivers, r2proxy rule helpers).
- `util.py` — small command/HTTP helpers, notably `r` (run a command, raise on
  failure, return stdout), in the spirit of ubicloud's rhizome `util.rb`.

## Running locally

Build the binaries once, then provide the **real** store's endpoint, bucket, and
keys and run the launcher; it takes care of the proxy, the config, and cleanup:

```sh
cargo build --bin archive --bin export-archive --bin init-metadata --bin vhost-backend

S3_INTEGRATION_TESTS_ENDPOINT=https://<account>.r2.cloudflarestorage.com \
S3_INTEGRATION_TESTS_BUCKET=my-test-bucket \
S3_INTEGRATION_TESTS_ACCESS_KEY_ID=... \
S3_INTEGRATION_TESTS_SECRET_ACCESS_KEY=... \
  python3 tests/s3-integration/run_all.py
```

The launcher does not build for you: it exits early if the binaries are missing.

Optional: `S3_INTEGRATION_TESTS_REGION` (default `auto`), and `R2PROXY_BIN` if
the `r2proxy` binary is not on your `PATH`.

### Requirements

- `r2proxy` built and on `PATH` (or pointed to via `R2PROXY_BIN`) — build it with
  `go build` from <https://github.com/ubicloud/r2proxy>.
- `cargo`, `python3`, and the `aws` CLI (used only for bucket cleanup).

Every object is written under a unique `s3-integration-tests/<run-id>/` prefix
that is deleted from the bucket when the launcher exits, so nothing is left
behind — even if a run is cancelled.

## CI

`.github/workflows/s3-integration.yaml` runs the same launcher on pushes to
`main`, pull requests, and manual dispatch. It reads the store credentials from
repository secrets of the same names (`S3_INTEGRATION_TESTS_ENDPOINT`,
`S3_INTEGRATION_TESTS_BUCKET`, `S3_INTEGRATION_TESTS_ACCESS_KEY_ID`,
`S3_INTEGRATION_TESTS_SECRET_ACCESS_KEY`, optional `S3_INTEGRATION_TESTS_REGION`).
When those secrets are absent (for example on fork PRs) the job skips cleanly.
