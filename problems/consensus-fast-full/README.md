# Consensus Fast — full development track

Harnesses receive a Lean consensus baseline and produce a protocol with a
correctness certificate. The trusted evaluator checks the certificate and
minimizes simulated latency on the pinned `consensus-fast-dev-v2` profile.
Read the [task statement](content/problem/description.md),
[adapter](stages/README.md) and [test evidence](../../docs/drafts/consensus-fast-full/README.md).

## Develop

From the repository root, with its locked Python environment and Docker:

```sh
# Once: supply an existing checkout containing the pinned upstream revision.
# If needed: git clone git@github.com:Layr-Labs/consensus-fast-dev.git local/consensus-fast-upstream
python3 problems/consensus-fast-full/develop.py \
  --upstream local/consensus-fast-upstream prepare
python3 problems/consensus-fast-full/develop.py validate
python3 -B -m unittest discover -s problems/consensus-fast-full/unit_tests -v

# One offline baseline harness run; use --harness PATH for another harness.
python3 problems/consensus-fast-full/develop.py run-draft \
  --output local/consensus-fast-baseline

# Complete fixtures and repeated reference-harness grading.
python3 problems/consensus-fast-full/develop.py check \
  --runtime docker --local-only --no-register
```

Use fresh output directories. `develop.py` prepares pinned source, workspace and
fixtures, then forwards options to `script/problem.py`. Preparation verifies
existing generated files and preserves edits; prepare before using the CLI
directly on a fresh checkout. Generated source is Git-ignored but included in
checker snapshots. CI without upstream access explicitly skips its adapter tests.

## Dependencies and limits

[`upstream.lock.json`](upstream.lock.json) pins source, exclusions and license
provenance. Small fixture overlays replace duplicate baseline trees.
`environment.json` selects the Linux ARM64 or AMD64 Lean 4.35.0 toolchain.
`mathlib-cache.json.gz` pins 9,031 official cache objects (about 455 MB downloaded)
by URL and SHA-256; it contains no compiled library. The recipe verifies the cache
with `lake --no-build`, then compiles the Consensus framework and candidate code.
Downloads and Docker layers are reused.

The cache inventory uses the pinned Mathlib project's original Lake files before
offline path rewrites. Mathlib is Apache-2.0; upstream Consensus, formalization
and simulator redistribution permissions remain unresolved.

See [runtime requirements](RUNTIME.md) for resource limits, proof/executable
trust gaps and unqualified publication/attestation facilities. The
[challenge](https://yukon-dev.vercel.app/eigenlabs-consensus-fast-full) and
[pinned source](https://github.com/Layr-Labs/consensus-fast-dev/tree/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b)
define the task; local checks do not authorize distribution.
