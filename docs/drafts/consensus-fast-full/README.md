# Consensus Fast — Historical v2 Evidence

> **Historical record:** This page preserves the November 25, 2026 review
> evidence for the **retired `consensus-fast-dev-v2`** adapter (33 simulated
> executions across 11 scenarios × 3 runs, equal-weight scenario mean, measured
> baseline **61,459,150 ns**). It does **not** describe the current v5 adapter.
>
> For the current **`consensus-fast-dev-v5`** adapter (4 scenarios × 21 decoys =
> **84 executions**, 40/20/20/20 worst-decoy behavioral weighting, pinned
> baseline **942,923,028 ns** at upstream revision
> `ad236f207878dc63db5b9478db5f3e769bc6fa8b`), see the
> [problem README](../../../beta/consensus-fast-full/README.md),
> [protected-stage adapter](../../../beta/consensus-fast-full/stages/README.md),
> and [runtime requirements](../../../beta/consensus-fast-full/RUNTIME.md).
>
> **Current v5 ARM64 Docker qualification summary:** Local native Linux ARM64
> Docker checks (`--runtime docker --local-only --no-register`) passed all 7
> evaluator and reference cases twice (both `valid` and the fresh `reference`
> harness scored **942,923,028 ns**; all 5 invalid/missing fixtures were
> rejected) using 21-way batched protocol multiplexing and per-decoy Linux
> seccomp-BPF (`confine.c`) worker subprocesses. Native AMD64 checks,
> publication archive export, Mac attested runtime support, and upstream
> redistribution licensing remain open verification gaps documented in
> [`RUNTIME.md`](../../../beta/consensus-fast-full/RUNTIME.md).

## Retired v2 benchmark summary

The retired `consensus-fast-dev-v2` draft supplied a pinned Lean consensus
baseline. A participant harness wrote protocol source and its certificate; the
trusted evaluator audited, extracted and compiled it, then graded 33 simulated
executions through protected candidate workers.

The v2 score was the ceiling of the equal-weight mean of eleven scenario means,
each over three executions, in nanoseconds. Lower was better; upstream scoring
was unchanged. The measured v2 baseline was **61,459,150 ns**.

## Complete v2 Docker checks (November 25, 2026)

The unmodified [ARM64 report](evidence/full-cached-20261125/arm64-report.json)
and [AMD64 report](evidence/full-cached-20261125/amd64-report.json) contain seven
cases from the retired v2 draft, each run twice in fresh containers:

| Case | Both attempts, on both targets |
| --- | --- |
| Valid baseline and fresh reference harness | Evaluated: 61,459,150 ns |
| Invalid proof, invalid certificate, unexpected file | Rejected without score |
| Empty submission, absent candidate directory | Rejected without score |

Each target completed 132 simulations, recording 78,672 callback exchanges with
a largest encoded callback of 1,133 bytes. All individual outcomes matched across
repetitions and targets. The reference harness copies the supplied baseline and
makes no model calls. Complete compressed logs accompany the reports; the
[inventory](evidence/full-cached-20261125/inventory.json) records their hashes.

Docker 29.9.3 ran native Linux ARM64 and **emulated AMD64 on ARM64**, with 14 CPUs
and 40,041 MiB daemon RAM; stages retained their declared resource limits.
This is not native x86, Mac VM or attested-run qualification.

## Evidence currency

The November 25, 2026 full reports bind retired v2 source
`bd6ac60ca3f99e04c5af7008ea1eb93bd27148a6260e760252cdb866acedf750`
and tools
`354e3412e734c8b37b22196dd7a0b83e9ba87da0d1b598da3d7eb62af630e372`.

They have since been superseded by the v5 upgrade (`consensus-fast-dev-v5` at
`Layr-Labs/consensus-fast-public@ad236f207878dc63db5b9478db5f3e769bc6fa8b`) and
retained unmodified as historical v2 records. Original reports have not been
relabeled as current checks. A fresh full check on the current v5 package is
required to qualify an exact release candidate or establish manager
`local_complete`.

Repository CI checks Python 3.11/3.12 and the shared Docker verification loop.
It does not run the full Consensus benchmark: without prepared upstream sources
it reports the expected adapter-suite skips.

## Reproduce current v5 checks

Follow the [problem README](../../../beta/consensus-fast-full/README.md)'s
preparation instructions, then run:

```sh
python3 beta/consensus-fast-full/develop.py check \
  --runtime docker --local-only --no-register
DOCKER_DEFAULT_PLATFORM=linux/amd64 \
  python3 beta/consensus-fast-full/develop.py check \
  --runtime docker --local-only --no-register
```

The CLI allocates fresh output directories. Keep generated source and tools
unchanged during a run. Prepared Lean libraries and downloads are reused.

## Sources and limits

- **Current v5:** [Challenge](https://yukon-dev.vercel.app/eigenlabs-consensus-fast-full),
  [pinned public upstream (`ad236f20`)](https://github.com/Layr-Labs/consensus-fast-public/tree/ad236f207878dc63db5b9478db5f3e769bc6fa8b),
  and [source/license pin](../../../beta/consensus-fast-full/upstream.lock.json).
- **Historical v2 (retired):** [v2 pinned rules](https://github.com/Layr-Labs/consensus-fast-dev/blob/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b/RULES.md)
  and [v2 evaluation specification](https://github.com/Layr-Labs/consensus-fast-dev/blob/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b/docs/performance-evaluation.md).

Mathlib is Apache-2.0; redistribution of the upstream Consensus formalization
and simulator remains unresolved (see `upstream.lock.json`).
[Runtime requirements](../../../beta/consensus-fast-full/RUNTIME.md) record
current v5 resource limits (`runtime.vm_tier = "large"`), unqualified archive
size, attestation, native x86, scratch-quota enforcement, and remaining
proof-to-executable/compiler/ABI and callback-timing gaps. This draft is
suitable for development source review; local checks do not establish
publication readiness.
