---
name: verify-openrsi-problems
description: Run the Problems source checks, Docker grading, signed package replay and seeded faults. Use after a change to problem authoring or evaluation.
---

# Verify OpenRSI Problems

## Launch

Run from the repository root on Apple Silicon macOS or x86-64 Linux. Use a local Docker daemon. Prepare the Python environment from `uv.lock` with `uv sync --locked`.

Start with a clean checkout. Do not commit or switch branches during verification. Verification reads the pinned base image from the fixture Dockerfiles. Preload it into the local daemon if it is missing. The Linux CI job preloads both architectures.

```sh
base=$(uv run --offline --locked python verify/problems.py --base-image)
docker pull "$base"
make verify-doctor
make verify
```

## Doctor

- Use a Docker context that shares this worktree with the daemon.
- The doctor checks the host architecture, local image, bind mount and pinned reader files. It also checks ARM64 execution on x86-64.
- On a containerd image store, ensure the `docker-buildx` CLI plugin is installed so `docker build` uses BuildKit and exports repeat-build referrers.
- If the cache is missing, populate it before running verification. The loop uses the cached input and runs Python with the uv lockfile in offline mode.

## Drive

Read the [feature map](features/README.md) for per-feature preconditions, commands, tests, and coverage boundaries before driving a specific path.

- Run `make verify` after each change. It checks Addition Chain and Echo 42 on native Docker. It prepares a Protected Stages delivery and sets `OPENRSI_STAGE_TEST_DELIVERY` for `make check`.
- The suite records the Consensus adapter skip when its pinned upstream tree is absent. All other skips fail verification; preparing that source runs the full adapter tests (`beta/consensus-fast-full/unit_tests/test_pinned_source.py` always runs offline).
- The loop replays the exact ARM64 Echo 42 delivery, signs it with a disposable key, then verifies it from a disposable catalog with the pinned Enchantment reader.
- `ecdsa-process-isolation` runs `verify/ecdsa_process_tests.py` in a read-only, network-disabled root container on the pinned base image, proving per-request compiler UID separation, workspace permissions, and detached-descendant cleanup on normal exit and timeout.
- ECDSA Sprint track binding (`problems/ecdsa-sprint/track.json` against `packages/ecdsa.fail/package-dev-v1/problem-set.json` and run limits) is validated in `make check` (`tests/test_problem_authoring.py`) and proved by `sprint-track-contract-mismatch` in `make verify PROVE=1`.
- `catalog-invariants` checks the open-closed data-driven catalog (each folder under `problems/` or `beta/` defines either `definition.json` or `track.json`, stable `problems/<id>/` defines a valid `content/problem/presentation.json` for verifier/UI auto-sync) and `source_digest` isolation (no `baselines/` directory or `*.baseline.json` inside `problems/<id>/` or `beta/<id>/`; non-execution baselines live under top-level `baselines/<problem-id>/`). The `source-digest-isolation` fault proves this offline in `make verify PROVE=1`.
- Recorded skip `ecdsa-case-selection`: the loop does not execute the pinned ECDSA Rust scorer or qualify its submission-derived test-case selection.
- Run `make verify PROVE=1` before handing off changes to the loop. It requires the child processes to reject the archive edit, invalid-candidate score, score drift and grader network call for the specified reasons, and a child check whose `docker info` prints a cannot-connect reason before its JSON object to save that reason under `Docker info --format failed:` instead of a JSON decode error.
- The `corrupt-gzip-manifest` fault checks that the CLI exits with a failure, saves the invalid manifest error in `report.json`, and prints no traceback before Docker starts.
- The `head-drift-during-verify` fault uses Git alone to check that verification rejects a clean checkout after a commit change and names both commits.
- The test suite sets Git environment variables that point at a second clean repository and checks that verification still rejects edits and commit changes in the checkout under test.
- The `duplicate-authorized-skip` fault uses synthetic unittest output. It checks that verification rejects a repeated Consensus skip and names the test.
- The `final-sweep-failure` fault calls the verifier's final sweep-and-discard step in a disposable directory and simulates a sweep failure. It checks that the run fails, records the sweep error, and keeps the diagnostic archive byte for byte. This fault runs without Docker.
- The `sprint-track-contract-mismatch` fault mutates a copy of `problems/ecdsa-sprint/track.json` so `problem.contract_sha256` disagrees with `packages/ecdsa.fail/package-dev-v1/problem-set.json` and checks that `script/problem.py validate` exits 1 with `Track differs from the pinned package contract.` and no traceback. This fault runs without Docker.
- The `pinned-source-checksum-mismatch` and `pinned-source-preserve-edits` faults build a disposable Git checkout from an offline synthetic fixture and check that `script/pinned_source.py` refuses a wrong `tree_sha256` without writing files, and refuses a modified materialized tree while keeping edited files and `SOURCES.json` intact. These faults run without Docker.
- The `republish-retired-release` fault publishes the checked Echo 42 delivery to a second disposable store and retires it with `publish-problem.py retire`. It then offers the same id and release with one more file in the package. `release-prepared` must exit 1 with `Release was already published with different contents`. The catalog must stay empty, `history.json` must keep its bytes, and the store must hold only the first archive.
- The `commit-golf-score-ceiling` fault removes the product ceiling in a scratch copy of `verifier/scoring.py`. The offline scorer test must fail because the changed scorer accepts a product one above the safe integer ceiling. This fault runs without Docker.
- The `commit-golf-fast-cache-invalidation` fault removes pre-compile dirty-key invalidation in a scratch copy of `check_fast.py`. The offline test inspects the on-disk index during parallel compilation. It must catch a stale key before either worker can replace its output. This fault runs without Docker.

## Evidence

- Read `.verify/evidence.json` for the latest verify or prove run. Read the linked run directory for exact commands, source and tool pins, image IDs, limits, grades, file hashes, skips and logs.
- A pass prints one provenance line. Read the child log when a check fails. After all checks and the final image sweep succeed, the verifier discards the large archives and retains their hashes, reports and logs.

## Cleanup

- Each run removes its scratch directory and disposable keys. The checker removes the containers and tags it created, and the loop's sweep removes this run's untagged scoped images after each child check and at the end of the run.
- Keep input images in the local cache. Remove a completed run directory only after its evidence is no longer needed. Leave other worktrees and daemon resources alone.

## Gotchas

- The Mac runs ARM64 natively. The Linux job runs AMD64 natively and uses QEMU for the separate ARM64 replay.
- The catalog replay uses local files and the vendored Enchantment reader. Live HTTPS delivery, installed Mac app behavior and official verifier admission need separate checks.
- The republished package is not graded again. The fault edits the copied manifest and report to name the changed archive, so only the release history can refuse it. It drives `release-prepared` only. `tests/test_problem_publisher.py` covers the legacy `release` writer.
- The fixtures qualify the checked problem paths and sampled limits. They do not qualify every problem, prove grader correctness, measure peak host memory or run live App Attest.
- All inputs are local fixtures. The commands do not use models, production services or operator signing credentials.
