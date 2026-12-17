# Commit Golf

Commit Golf (`beta/commit.golf`) is a Lean 4 hiding vector commitment problem materialized from pinned upstream commits via `script/pinned_source.py`, with a single-read submission policy gate (`verifier/check_submission.py`), an incremental `.olean` fast checker (`check_fast.py`), and an isolated CGP1 trusted scorer (`score.py`).

## Sub-features

- `commit-golf-submission-policy` rejects symlinks, FIFOs, disallowed paths, duplicate claim JSON keys, oversized files (> 512 B claim, > 8 MiB file, > 32 MiB total), and disallowed Lean imports without blocking or rereading candidate files.
- `commit-golf-fast-cache` compiles a single validated candidate snapshot with pre-compile dirty-key invalidation, `skipKernelTC` preflight rejection in quick mode, and `RLIMIT_FSIZE`-capped full replay exports.
- `commit-golf-scorer-envelope` enforces CGP1 binary envelope bounds, exact integer score ceiling (`<= 2^53 - 1`), resource-bounded verifier execution, and clean exit-code classification.
- `commit-golf-prove-faults` proves `verify/problems.py --prove` turns red on `commit-golf-score-ceiling` and `commit-golf-fast-cache-invalidation` without Docker.

## How to get to it (user POV)

- Run `uv run --offline --locked python -m unittest tests.test_commit_golf tests.test_commit_golf_package -v` (also run by `make check` and `make verify`).
- Run `make verify PROVE=1` to verify catalog invariants (`beta/commit.golf` definition, presentation, and source-digest isolation) and both `commit-golf-*` seeded faults.
- Run the opt-in Linux x86-64 workflow `.github/workflows/commit-golf-qualify.yml` (or `beta/commit.golf/develop.py --upstream <checkout> check --runtime docker --local-only --no-register`) to qualify the real Lean 4 / Mathlib dependency image and fixtures.

## Driving it with unittest and verify/problems.py

Preconditions:

- Locked Python environment synced (`uv sync --locked`).
- No Docker daemon, Lean toolchain, or network access is required for offline evaluator tests, package contract checks, or `prove_commit_golf` seeded faults.

- **Run offline evaluator and package suites.** Run `uv run --offline --locked python -m unittest tests.test_commit_golf tests.test_commit_golf_package -v`. Every test passes (`OK`, 0 skips), covering CGP1 envelopes, score ceiling, duplicate-key and FIFO/symlink rejection, single-snapshot incremental caching, `RLIMIT_FSIZE` export capping, pinned upstream materialization, and Dockerfile probes.
- **Verify catalog invariants and seeded faults.** Run `make verify PROVE=1` (or `uv run --offline --locked python -m unittest tests.test_verify_seeded_faults -v` for offline catalog checks). `.verify/evidence.json` records `catalog-invariants` passing across `beta/commit.golf` and `turned_red: true` for both `commit-golf-score-ceiling` and `commit-golf-fast-cache-invalidation`.
- **Qualify real Lean 4 / Mathlib path on Linux x86-64.** Trigger `.github/workflows/commit-golf-qualify.yml` (label `qualify-commit-golf` or `workflow_dispatch`) on a 16-vCPU Linux x86-64 runner. It fetches the pinned upstream commit, runs `develop.py --upstream ... prepare`, builds `Dependencies.Dockerfile` (including `selftest_wrapper.py` against real `lean`, `lean4export`, `commit-golf-verify`, and `commit-golf-fastcheck`), and qualifies the fixture suite in Docker.

## Gotchas

- `make verify` and `Checks/verify-docker` do not build the multi-gigabyte Lean 4 / Mathlib dependency image or execute real Lean binaries; `test_commit_golf.py` exercises the Python orchestration with subprocess stubs, and real Lean/Mathlib qualification requires Linux x86-64 via `.github/workflows/commit-golf-qualify.yml`.
- `beta/commit.golf/verifier/{Challenge.lean.in,artifact.py,comparator.json,scoring.py}` must stay byte-identical to the pinned upstream commit in `upstream.lock.json`; `check_submission.py` carries OpenRSI boundary hardening documented in `verifier/NOTICE`.
