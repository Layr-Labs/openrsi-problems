# Consensus Fast — full development track

Harnesses receive a Lean consensus baseline and produce a protocol with a
correctness certificate. The trusted evaluator kernel-replays the certificate,
regenerates the adapter C from replayed declarations, and minimizes simulated
latency on the pinned `consensus-fast-dev-v5` profile (4 scenarios × 21 decoys
= 84 executions, 40/20/20/20 worst-decoy behavioral weighting).
Read the [task statement](content/problem/description.md),
[adapter](stages/README.md) and [historical v2 test evidence](../../docs/drafts/consensus-fast-full/README.md).

## Develop

From the repository root, with its locked Python environment and Docker:

```sh
# Once: supply an existing checkout containing the pinned upstream revision.
# If needed: git clone https://github.com/Layr-Labs/consensus-fast-public.git local/consensus-fast-public
python3 beta/consensus-fast-full/develop.py \
  --upstream local/consensus-fast-public prepare
python3 beta/consensus-fast-full/develop.py validate
python3 -B -m unittest discover -s beta/consensus-fast-full/unit_tests -v

# One offline baseline harness run; use --harness PATH for another harness.
python3 beta/consensus-fast-full/develop.py run-draft \
  --output local/consensus-fast-baseline

# Complete fixtures and repeated reference-harness grading.
python3 beta/consensus-fast-full/develop.py check \
  --runtime docker --local-only --no-register
```

Use fresh output directories. `develop.py` prepares pinned source, workspace and
fixtures, then forwards options to `script/problem.py`. Preparation verifies
existing generated files and preserves edits; prepare before using the CLI
directly on a fresh checkout. Generated source is Git-ignored but included in
checker snapshots. CI without upstream access explicitly skips its adapter tests.

## Dependencies and limits

[`upstream.lock.json`](upstream.lock.json) pins the clean public `v5` release
snapshot (`ad236f207878dc63db5b9478db5f3e769bc6fa8b`), exclusions, and license
provenance. Small fixture overlays replace duplicate baseline trees.
`environment.json` selects the Linux ARM64 or AMD64 Lean 4.35.0 toolchain.
`mathlib-cache.json.gz` pins 9,031 official cache objects (about 455 MB downloaded)
by URL and SHA-256; it contains no compiled library. The recipe verifies the cache
with `lake --no-build`, builds immutable organizer modules with `:c` checked
against `simulator/ORGANIZER_C.json`, and compiles candidate code only inside
protected stages. Downloads and Docker layers are reused.

The cache inventory uses the pinned Mathlib project's original Lake files before
offline path rewrites. Mathlib is Apache-2.0; although `consensus-fast-public`
is public, it carries no license file and upstream Consensus, formalization,
and simulator redistribution permissions remain unresolved.

See [runtime requirements](RUNTIME.md) for resource limits, proof/executable
trust gaps and unqualified publication/attestation facilities. The
[challenge](https://yukon-dev.vercel.app/eigenlabs-consensus-fast-full) and
[pinned source](https://github.com/Layr-Labs/consensus-fast-public/tree/ad236f207878dc63db5b9478db5f3e769bc6fa8b)
define the task; local checks do not authorize distribution.
