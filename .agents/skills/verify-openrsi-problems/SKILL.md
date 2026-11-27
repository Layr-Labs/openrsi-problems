---
name: verify-openrsi-problems
description: Run the Problems source checks, Docker grading, signed package replay and seeded faults. Use after a change to problem authoring or evaluation.
---

# Verify OpenRSI Problems

## Launch

Run from the repository root on Apple Silicon macOS or x86-64 Linux. Use a local Docker daemon. Prepare the Python environment from `uv.lock` with `uv sync --locked`.

Start with a clean checkout. Verification reads the pinned base image from the fixture Dockerfiles. Preload it into the local daemon if it is missing. The Linux CI job preloads both architectures.

```sh
base=$(uv run --offline --locked python verify/problems.py --base-image)
docker pull "$base"
make verify-doctor
make verify
```

## Doctor

- Use a Docker context that shares this worktree with the daemon.
- The doctor checks the host architecture, local image, bind mount and pinned reader files. It also checks ARM64 execution on x86-64.
- If the cache is missing, populate it before running verification. The loop uses the cached input and runs Python with the uv lockfile in offline mode.

## Drive

- Run `make verify` after each change. It prepares a Protected Stages delivery and sets `OPENRSI_STAGE_TEST_DELIVERY` for `make check`.
- Run `make verify PROVE=1` before handing off changes to the loop. It requires the child processes to catch each seeded fault for its specified reason.
- The pinned ECDSA scorer derives its test cases from the submission. This loop does not test ECDSA.

## Feature map

| Feature | Path through the loop | Expected result |
| --- | --- | --- |
| Protected Stages | Prepared Docker delivery and unit suite | The tests exercise the broker using the prepared evaluator. |
| Addition Chain | Native Docker, plus ARM64 replay on x86-64 Linux | Complete grades agree across runs. Prove mode catches a scored invalid chain. |
| Echo 42 | Native Docker, rebuilt ARM64 delivery, and replay of the same package | Files and complete grades agree. Prove mode catches score drift and a grader network call. |
| Kissing number in 11 dimensions | Native Docker, ARM64 delivery, and replay of the same package | Complete grades agree, including for the 594-point AlphaEvolve fixture. The display rule recovers the point count and target, and the forced full scan takes under one second on one CPU. Prove mode catches rounding and a scorer that compares against only the two endpoints' norms. |
| Signed catalog | Sign both checked releases with a disposable key and verify them with the pinned Enchantment reader | The manifest and archive hashes match the checked deliveries. Prove mode catches an edited archive. |

## Evidence

- Read `.verify/evidence.json` for the latest verify or prove run. Read the linked run directory for exact commands, source and tool pins, image IDs, limits, grades, file hashes, skips and logs.
- A pass prints one provenance line. Read the child log when a check fails. Passing runs retain archive hashes, reports and logs, then discard the large archives.

## Cleanup

- Each run removes its scratch directory and disposable key. The checker removes the containers and image references it created.
- Keep input images in the local cache. Remove a completed run directory only after its evidence is no longer needed. Leave other worktrees and daemon resources alone.

## Gotchas

- The Mac runs ARM64 natively. The Linux job runs AMD64 natively and uses QEMU for the separate ARM64 replay.
- The kissing timing workload uses 868 points with distinct norms and dense coefficients near the cap. It forces all 376,278 distance comparisons even after a violation, and measures parsing and scoring in the native container. It does not establish an 868-point packing or measure emulated speed.
- The catalog replay uses local files and the vendored Enchantment reader. Live HTTPS delivery, installed Mac app behavior and official verifier admission need separate checks.
- The fixtures qualify the checked problem paths and sampled limits. They do not qualify every problem, prove grader correctness, measure peak host memory or run live App Attest.
- All inputs are local fixtures. The commands do not use models, production services or operator signing credentials.
