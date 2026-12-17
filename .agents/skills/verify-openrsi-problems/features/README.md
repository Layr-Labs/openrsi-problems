# OpenRSI Problems verification map

This directory is the maintained source for verifying the user-facing authoring, packaging, track-validation, pinning, and isolation behavior of OpenRSI Problems. Read this index before driving a check, then follow the matching feature file.

## Baseline preconditions

- Run from the `openrsi-problems` repository root on Apple Silicon macOS (`arm64`) or x86-64 Linux (`amd64`).
- Start with a clean Git checkout; do not commit or switch branches during a `make verify` run.
- Sync the locked Python environment with `uv sync --locked` so offline `uv run --offline --locked` commands work without network access.
- For Docker-backed features, ensure a local Docker daemon is running with the pinned fixture base image preloaded (`docker pull "$(uv run --offline --locked python verify/problems.py --base-image)"`) and `make verify-doctor` exits `0`.
- Keep all check outputs, disposable catalogs, and non-execution baseline data outside tracked problem folders (outputs under `local/` or `.verify/runs/`; baselines under top-level `baselines/<problem-id>/`, never inside `problems/<id>/` or `beta/<id>/` where they mutate `source_sha256`).

## Driving conventions

- Start from the baseline state unless a feature file lists an additional precondition (such as a prepared upstream checkout for Consensus Fast).
- Run the full offline test suite via `make check`, the real Docker-backed loop via `make verify`, and seeded fault proofs via `make verify PROVE=1`.
- Use literal commands from each feature file; keep `--offline`, `--locked`, `--no-register`, and `--local-only` flags unchanged.
- Never weaken a check or skip an unexpected failure to force a green run.
- Keep proof artifacts under `.verify/runs/` and `.verify/evidence.json`; cleanup removes scratch directories, disposable keys, and scoped dangling images only.

## Proof and skip reporting

- Capture the exact command, exit code, report or unittest output, and resulting state (such as `.verify/evidence.json`, `report.json`, or preserved file bytes).
- For `make verify` and `make verify PROVE=1`, verify `.verify/evidence.json` records `passed: true`, non-zero fixture/grade/unit counts, and `turned_red: true` for every seeded fault in prove mode.
- Record any unreachable path with the attempted command and the unmet precondition (for example, `beta/consensus-fast-full/content/problem/resources/upstream` missing, or the pinned ECDSA Rust scorer's `ecdsa-case-selection` skip).
- Never claim a skipped entry point was verified through a different path.

## Feature entry contract

Each feature file starts with an H1 title and one paragraph describing the user-visible behavior. It then uses exactly four H2 sections in this order:

1. `Sub-features` lists short IDs with one line for each behavior.
2. `How to get to it (user POV)` lists every user entry point.
3. `Driving it with <harness>` starts with `Preconditions:` and uses labeled bullets that pair each user action with an exact command and observable result.
4. `Gotchas` lists traps, unmet preconditions, and explicit verification boundaries.

## Features

- [Package contract checks](./package-contract-checks.md) covers `script/problem.py` validation, open-closed catalog and `source_digest` isolation invariants, Docker fixture/reference grading, Protected Stages delivery, ARM64 Echo replay, disposable catalog signing/verification, and core prove-mode faults.
- [Consensus Fast](./consensus-fast.md) covers the offline pinning tests that always run, the authorized adapter skip when upstream is absent, and full preparation/validation/Docker checks when upstream is prepared.
- [ECDSA Sprint](./ecdsa-sprint.md) covers `problems/ecdsa-sprint/track.json` validation, exact package contract binding, run-limit bounds, runtime envelope checks, and the `sprint-track-contract-mismatch` fault proof.
- [Pinned source](./pinned-source.md) covers shared `script/pinned_source.py` + `upstream.lock.json` materialization, checksum verification, local-edit preservation, and the `pinned-source-*` fault proofs.
- [ECDSA process isolation](./ecdsa-process-isolation.md) covers stateless HTTP concurrency, Docker-isolated multi-UID compiler execution and descendant cleanup, and the explicit `ecdsa-case-selection` boundary.
- [Commit Golf](./commit-golf.md) covers offline evaluator/envelope/cache unit tests, package and upstream pinning checks, `commit-golf-*` prove-mode faults, and the explicit Linux x86-64 Lean/Mathlib qualification boundary.
