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
| Echo 42 | Native Docker, rebuilt ARM64 delivery, and replay of the same package | Files and complete grades agree. Evidence records both architectures and any x86-64 comparison skip. Prove mode catches score drift and a grader network call. |
| Kissing number in 11 dimensions | Native Docker, ARM64 delivery, replay of the same package, and one-CPU native timing | Complete grades agree. Docker checks fixture status and evaluated scores under the shared `checks.json` contract. The problem's unit tests check invalid reasons and measure the fixed-point dot error. The catalog matches the environment and the displayed value matches the native metric. The near-cap record, late violation, dense radical-contact and exact 60-degree contact workloads pass the timing gate. Prove mode catches rounding in both mixed-sign branches, a half-width error band through the dot error test and an invalid fixture, and an evaluation slowed past the same timing gate. |
| Signed catalog | Sign both checked releases with a disposable key and verify them with the pinned Enchantment reader | The manifest and archive hashes match the checked deliveries. Prove mode catches an edited archive. |

## Evidence

- Read `.verify/evidence.json` for the latest verify or prove run. Read the linked run directory for exact commands, source and tool pins, image IDs, limits, grades, file hashes, skips and logs.
- A pass prints one provenance line. Read the child log when a check fails. Passing runs retain archive hashes, reports and logs, then discard the large archives.

## Cleanup

- Each run removes its scratch directory and disposable key. The checker removes the containers and image references it created.
- Keep input images in the local cache. Remove a completed run directory only after its evidence is no longer needed. Leave other worktrees and daemon resources alone.

## Gotchas

- The Mac runs ARM64 natively and records the x86-64 comparison as skipped. The Linux job compares native x86-64 grades against ARM64 replay under QEMU.
- The kissing timer records five samples per workload on one native CPU. It requires equal harness and scorer memory limits. The workload builder records comparisons through the first duplicate, and a separate untimed pass records exact checks when the scorer exposes them. Each median must be finite, positive, and under one second. The harness timeout covers all five samples. The scorer timeout applies to each scoring command.
- The Python 3.11 CI job skips the kissing grader tests. The Python 3.12 CI job and this loop run them.
- The 868-point timing submissions contain repeated directions. The timer measures native speed only.
- The catalog replay uses local files and the vendored Enchantment reader. Live HTTPS delivery, installed Mac app behavior and official verifier admission need separate checks.
- The fixtures qualify the checked problem paths and sampled limits. They do not qualify every problem, prove grader correctness, measure peak host memory or run live App Attest.
- All inputs are local fixtures. The commands do not use models, production services or operator signing credentials.
