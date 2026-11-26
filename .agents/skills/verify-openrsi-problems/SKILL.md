---
name: verify-openrsi-problems
description: Run the Problems source checks, Docker grading, signed package replay and seeded faults. Use after a change to problem authoring or evaluation.
---

# Verify OpenRSI Problems

## Launch

Run from the repository root on Apple Silicon macOS or x86-64 Linux. Use a local Docker daemon. Prepare the Python environment from `uv.lock` with `uv sync --locked`.

Set the base image to the digest used by the fixture Dockerfiles. Preload that image into the local daemon before starting verification. The Linux CI job shows how to populate both architectures from the upstream Python image.

```sh
export OPENRSI_VERIFY_BASE_IMAGE=python:3.12.11-slim-bookworm@sha256:519591d6871b7bc437060736b9f7456b8731f1499a57e22e6c285135ae657bf7
make verify-doctor
make verify
```

## Doctor

- Use a Docker context that shares this worktree with the daemon.
- The doctor checks the host architecture, local image, bind mount and pinned reader files. It also checks ARM64 execution on x86-64.
- If the cache is missing, populate it before running verification. The loop uses the cached input and runs Python with the uv lockfile in offline mode.

## Drive

- Run `make verify` after each change. It checks Addition Chain and Echo 42 on native Docker. It prepares a Protected Stages delivery and sets `OPENRSI_STAGE_TEST_DELIVERY` for `make check`.
- The loop replays the exact ARM64 Echo 42 delivery, signs it with a disposable key, then verifies it from a disposable catalog with the pinned Enchantment reader.
- Run `make verify PROVE=1` before handing off changes to the loop. It requires the child processes to reject the archive edit, invalid-candidate score, score drift and grader network call for the specified reasons.
- Run `make verify-ecdsa` separately. It requires `OPENRSI_ECDSA_IMAGE` to contain an immutable local Docker image ID. Build the prepared ARM64 evaluator from the source pins and Dockerfiles in `docs/publishing.md`. The diagnostic uses the checked-in starter and a behaviorally equivalent variant. It requires identical repeated control output and compares the first expected point that the scorer actually reports.
- ECDSA is known failing from the pinned source. The scorer passes submitted operations to `fiat_shamir_seed`, then uses the resulting stream to make the point pairs. The diagnostic reports a counterexample if the first expected point changes. A matching point is inconclusive because the scorer does not expose the remaining cases.

## Evidence

- Read `.verify/evidence.json` for the latest verify or prove run. Read the linked run directory for exact commands, source and tool pins, image IDs, limits, grades, file hashes, skips and logs.
- A pass prints one provenance line. Read the child log when a check fails. Keep the full run directory with the evidence during review.
- The ECDSA diagnostic writes its separate evidence under `.verify/ecdsa/`.

## Cleanup

- Each run removes its scratch directory and disposable key. The checker removes the containers and image references it created.
- Keep input images in the local cache. Remove a completed run directory only after its evidence is no longer needed. Leave other worktrees and daemon resources alone.

## Gotchas

- The Mac runs ARM64 natively. The Linux job runs AMD64 natively and uses QEMU for the separate ARM64 replay.
- The catalog replay uses local files and the vendored Enchantment reader. Live HTTPS delivery, installed Mac app behavior and official verifier admission need separate checks.
- The fixtures qualify the checked problem paths and sampled limits. They do not qualify every problem, prove grader correctness, measure peak host memory or run live App Attest.
- All inputs are local fixtures. The commands do not use models, production services or operator signing credentials.
