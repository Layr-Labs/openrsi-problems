# Package contract checks

Package contract checks validate problem definitions and environments, build and grade Docker fixtures and reference harnesses (including Protected Stages), replay exact ARM64 deliveries, sign and verify a disposable catalog with the pinned Enchantment reader, and prove that seeded faults turn the loop red.

## Sub-features

- `pkg-validate` checks problem source layout, constraints, presentation metadata, and `environment.json` without Docker.
- `pkg-catalog-invariants` enforces the open-closed data-driven catalog (`problems/<id>/` defines `definition.json` + valid `content/problem/presentation.json` for verifier/UI auto-sync, tracks define `track.json`) and `source_digest` isolation (no `baselines/` directory or `*.baseline.json` inside `problems/<id>/` or `beta/<id>/`; baselines belong under top-level `baselines/<problem-id>/`).
- `pkg-docker-grade` builds and grades `examples/addition-chain`, `beta/echo.42`, and `examples/protected-stages` twice per case in offline Docker containers.
- `pkg-delivery-replay` verifies repeated Echo 42 ARM64 builds produce identical evaluator images and `--prepared` replay matches bytes and grades.
- `pkg-catalog-sign` signs the Echo 42 delivery with a disposable key via `script/publish-problem.py` and verifies it with the vendored Enchantment reader.
- `pkg-prove-faults` confirms tampered archives, invalid-candidate acceptance, score drift, grader network calls, corrupt gzip manifests, `docker-info-reason`, HEAD drift, duplicate skips, sweep failures, `source-digest-isolation`, and retired-release republication all fail for their exact expected reasons.

## How to get to it (user POV)

- Run `make verify-doctor` to check host, Docker, bind-mount, and pinned reader readiness.
- Run `make verify` to execute the full package contract loop and unit test suite.
- Run `make verify PROVE=1` to run the full loop plus all seeded fault proofs.
- Run `uv run --offline --locked python script/problem.py validate <problem-dir>` or `check <problem-dir> --runtime docker --local-only --no-register --output <dir>` directly while authoring.
- Run `make check` for offline unit tests covering `tests/test_problem_check.py`, `tests/test_problem_preparation.py`, `tests/test_problem_publisher.py`, `tests/test_protected_stages.py`, `tests/test_protected_stages_docker.py`, `tests/test_authoring_and_verify_regressions.py`, `tests/test_corrupt_gzip_dependency_error.py`, `tests/test_verify_catches_head_drift.py`, `tests/test_verify_rejects_duplicate_skips.py`, `tests/test_verify_keeps_archive_on_sweep_failure.py`, and `tests/test_verify_seeded_faults.py`.

## Driving it with verify/problems.py and script/problem.py

Preconditions:

- Clean Git checkout with `uv sync --locked` complete.
- Local Linux Docker daemon running with the pinned base image preloaded.

- **Doctor preflight.** Check host architecture, pinned Enchantment reader hashes, Docker engine version, and bind mounts. Run `make verify-doctor`. Command exits `0`, prints `PASS commit=...`, and writes `.verify/runs/doctor-*/evidence.json`.
- **Validate source offline.** Validate a starter package without Docker. Run `uv run --offline --locked python script/problem.py validate examples/addition-chain`. Exit code `0` and JSON stdout report `"valid": true` with `problem_id` and `source_sha256`.
- **Drive native grading, replay, and catalog verification.** Run `make verify`. Exit code `0`, stdout ends with `PASS commit=...`, and `.verify/evidence.json` records `passed: true`, `catalog-invariants`, Protected Stages + Addition Chain + Echo 42 grades, `catalog` signed release metadata (with `catalog-verify.log` recording `{"verified_packages": 1}`), and discarded large archives after the final image sweep.
- **Prove seeded faults.** Run `make verify PROVE=1`. Exit code `0` and `.verify/evidence.json` records `"turned_red": true` under `faults` for every seeded fault including `tampered-archive`, `invalid-acceptance`, `grade-drift`, `grader-network`, `corrupt-gzip-manifest`, `docker-info-reason`, `head-drift-during-verify`, `duplicate-authorized-skip`, `final-sweep-failure`, `source-digest-isolation`, and `republish-retired-release`.
- **Fast offline regression suite.** Without Docker, run `make check` (or `uv run --offline --locked python -m unittest tests.test_verify_seeded_faults -v`). All offline tests pass; `test_protected_stages_docker` skips unless `OPENRSI_STAGE_TEST_DELIVERY` is set by `make verify`.

## Gotchas

- `make verify` rejects dirty working trees and any commit/branch change between `start` and `end`.
- On macOS (`arm64`), `linux-amd64-native` and `linux-arm64-qemu` are recorded skips; x86-64 Linux CI exercises both native AMD64 and QEMU ARM64 replay.
- On a Docker engine using the containerd image store (`io.containerd.snapshotter.v1`), `docker build` requires the `docker-buildx` CLI plugin; without it, the legacy builder omits top-level `io.containerd.manifest.subject` referrers and `echo-delivery` fails the referrer check.
- `make verify` tests local fixtures and the vendored Enchantment reader; it does not test live HTTPS delivery, installed Mac app behavior, App Attest, or peak host memory.
- Running `script/problem.py check` with `--output` inside the problem source directory fails validation; always point `--output` outside the source folder.
