# Consensus Fast review evidence

The [problem](../../../problems/consensus-fast-full/README.md) supplies a pinned
Lean consensus baseline. A participant harness writes protocol source and its
certificate; the trusted evaluator audits, extracts and compiles it, then grades
33 simulated executions through protected candidate workers.

The score is the ceiling of the equal-weight mean of eleven scenario means,
each over three executions, in nanoseconds. Lower is better; upstream scoring is
unchanged. The measured baseline is **61,459,150 ns**.

## Complete Docker checks

The unmodified [ARM64 report](evidence/full-cached-20261125/arm64-report.json)
and [AMD64 report](evidence/full-cached-20261125/amd64-report.json) contain seven
cases, each run twice in fresh containers:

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

The November 25 full reports bind source
`bd6ac60ca3f99e04c5af7008ea1eb93bd27148a6260e760252cdb866acedf750`
and tools
`354e3412e734c8b37b22196dd7a0b83e9ba87da0d1b598da3d7eb62af630e372`.

Subsequent tooling/CI fixes and the November 30 documentation cleanup are not
covered by that exact source/tool pair. The cleanup removes obsolete status
claims and development history; evaluator code, dependencies, fixture inputs,
limits and scoring are unchanged. Original reports have not been relabeled as
current checks. A fresh full check is required to qualify an exact current
package or establish manager `local_complete`.

Repository CI checks Python 3.11/3.12 and the shared Docker verification loop.
It does not run the full private-source Consensus benchmark: without upstream
access it reports the specific expected adapter-suite skip.

## Reproduce

Follow the problem README's preparation instructions, then run:

```sh
python3 problems/consensus-fast-full/develop.py check \
  --runtime docker --local-only --no-register
DOCKER_DEFAULT_PLATFORM=linux/amd64 \
  python3 problems/consensus-fast-full/develop.py check \
  --runtime docker --local-only --no-register
```

The CLI allocates fresh output directories. Keep generated source and tools
unchanged during a run. Prepared Lean libraries and downloads are reused.

## Sources and limits

[Challenge](https://yukon-dev.vercel.app/eigenlabs-consensus-fast-full),
[pinned rules](https://github.com/Layr-Labs/consensus-fast-dev/blob/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b/RULES.md),
[evaluation specification](https://github.com/Layr-Labs/consensus-fast-dev/blob/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b/docs/performance-evaluation.md)
and [source/license pin](../../../problems/consensus-fast-full/upstream.lock.json)
record provenance. Mathlib is Apache-2.0; redistribution of the private upstream,
imported formalization and simulator remains unresolved.

[Runtime requirements](../../../problems/consensus-fast-full/RUNTIME.md) record
unqualified archive size, attestation, native x86 and scratch-quota enforcement.
Imported-proof-object trust, proof-to-executable/compiler/ABI assurance and
callback timing gaps remain open. This draft is suitable for development source
review; local checks do not establish publication readiness.
