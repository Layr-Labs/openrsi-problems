# ECDSA process isolation

ECDSA process isolation verifies that the `problems/ecdsa.fail` stateless evaluator sidecar runs concurrent candidate builds under separate UIDs with unreadable sibling workspaces and reaps detached descendant processes on completion and timeout, while keeping its scope explicitly distinct from full Rust scorer case selection.

## Sub-features

- `ecdsa-http-concurrency` verifies stateless `/healthz` and `/score` HTTP concurrency, slot caps, and candidate digest handling in `tests/test_ecdsa_parallel_evaluation.py`.
- `ecdsa-uid-isolation` runs three overlapping real benchmark subprocesses under distinct UIDs (`20001..20003`) in Docker and proves cross-request reads and writes fail with `PermissionError`.
- `ecdsa-descendant-cleanup` proves detached session-leader child processes are killed after both normal completion and `BUILD_TIMEOUT`/`RUN_TIMEOUT` expiration.
- `ecdsa-case-selection-boundary` explicitly records `ecdsa-case-selection` as skipped in `.verify/evidence.json` because the pinned ECDSA Rust scorer and its submission-derived test cases are not executed by this loop.

## How to get to it (user POV)

- Run `uv run --offline --locked python -m unittest tests.test_ecdsa_parallel_evaluation -v` (included in `make check` and `make verify`) for host-safe HTTP and concurrency tests.
- Run `make verify` to execute `verify/ecdsa_process_tests.py` inside the isolated Docker root container (`ecdsa-process-isolation` step).
- Run `uv run --offline --locked python -m unittest tests.test_verify_rejects_duplicate_skips.DuplicateVerifySkipTests.test_ecdsa_process_checks_use_the_pinned_isolated_container tests.test_verify_rejects_duplicate_skips.DuplicateVerifySkipTests.test_ecdsa_process_failure_is_not_waived_as_a_skip -v` to verify the container invocation flags and non-waivable failure handling without Docker.

## Driving it with verify/problems.py and unittest

Preconditions:

- Locked Python environment synced (`uv sync --locked`).
- For `ecdsa-uid-isolation` and `ecdsa-descendant-cleanup`, a clean checkout and local Linux Docker daemon with the pinned base image preloaded (`make verify-doctor` passes).

- **Run stateless sidecar HTTP concurrency tests.** Run `uv run --offline --locked python -m unittest tests.test_ecdsa_parallel_evaluation -v`. All tests pass with zero skips and no Docker or Rust toolchain required.
- **Verify container isolation flags offline.** Run `uv run --offline --locked python -m unittest tests.test_verify_rejects_duplicate_skips.DuplicateVerifySkipTests.test_ecdsa_process_checks_use_the_pinned_isolated_container tests.test_verify_rejects_duplicate_skips.DuplicateVerifySkipTests.test_ecdsa_process_failure_is_not_waived_as_a_skip -v`. Both tests pass, proving `--network none`, `--user 0:0`, `--read-only`, `--pids-limit 128`, `--memory 2g`, read-only `/source` bind mount, and non-waivable failures.
- **Run live multi-UID Docker isolation tests.** Run `make verify`. `ecdsa-process-isolation` executes `verify/ecdsa_process_tests.py -v` inside the pinned container, exits `0`, writes `.verify/runs/<run>/ecdsa-process-isolation.log`, and records `checks["ecdsa-process-isolation"]` in `.verify/evidence.json`.

## Gotchas

- Never run `verify/ecdsa_process_tests.py` directly on the host; it refuses to run unless `OPENRSI_ECDSA_PROCESS_TEST=1` and `geteuid() == 0` inside the isolated Docker container started by `verify/problems.py`.
- Passing `ecdsa-process-isolation` proves process UID separation, workspace permissions, and descendant cleanup using synthetic Python benchmark scripts; it does **not** compile Rust circuits or qualify the pinned ECDSA scorer's submission-derived case selection (`ecdsa-case-selection` skip).
- Failures in `ecdsa-process-isolation` are hard verification failures and are never waived as a skip.
