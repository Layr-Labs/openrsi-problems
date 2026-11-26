# Runtime qualification

## Exercised target

The [retained November 23 check](../../docs/drafts/consensus-fast-full/evidence/20261123-interrupted/report.json)
used native Linux ARM64 Docker 29.9.3, 14 CPUs and 40,041 MiB RAM.
Dependency, evaluator and reference images built. Proof compilation, certificate
audit, extraction and native compilation passed; 21 simulations completed across
seven scenarios before cancellation at `honest-behaving-n10`, index 0.
There is **no final score or completed fixture suite**. Cancellation does not
establish an x86 requirement. See the [evidence summary](../../docs/drafts/consensus-fast-full/README.md).

Subsequent November 25 native ARM64 offline harness evaluation completed all 33
simulations and measured the baseline at **61,459,150 ns**. The report is retained
locally at `local/experiments/consensus-fast-baseline-20261125-1/report.json`.
That run used the former source-built dependencies, not the new official cache.

The dependency recipe now pins both Linux ARM64 and AMD64 Lean 4.35.0 archives,
nine Lake packages, and 9,031 official Mathlib cache objects. The toolchain is
selected for the target; cached proof objects and generated C are shared.
`prepare_libraries.py` verifies Mathlib with `lake --no-build`, then builds only
the consensus framework and auditor. Native candidate code is compiled in its
protected stage for the selected architecture. Stable `dependency-lock.json`
inputs are checked against `environment.json`. Publication size remains
unqualified. No online package installation or candidate access to dependency
caches is permitted during evaluation.

`build.py` seals bounded Lean source into JSON. `score.py` orchestrates five
protected stages. Only the protocol worker loads candidate native code; trusted
simulator state and aggregation stay outside it. [Stage documentation](stages/README.md)
defines transfers, callback serialization and assurance limits.

## Declared limits

`environment.json` is authoritative:

- Harness/source packaging: 512 MiB, one CPU, 60 seconds each.
- Trusted scorer: 2 GiB, one CPU, 12,000 seconds.
- Protected stages: 10 GiB, four CPUs, 256 PIDs, 1 GiB private tmpfs.
- Stage deadlines: proof 1,800 seconds; audit 600; extraction 1,250; compilation
  1,200; protocol 600 per session, plus a trusted 600-second scenario check.
- Protocol transport: 8 MiB JSON messages, 1,000,000 exchanges, 1 GiB total output.
- Proof/audit transfers: 1 GiB/20,000 files; extraction/compilation:
  512 MiB/5,000 files; protocol receives a library up to 512 MiB.
- Source: 1,000 entries, 8 MiB/file, 32 MiB total; sealed artifact: 64 MiB.
- Free staging disk: 16 GiB preflight allowance, not a hard scratch quota.

Earlier baseline transfers measured 75 entries/75,503,357 bytes for proof imports
and 1,258 entries/184,155,079 bytes for extracted output. Limits were corrected
accordingly. The completed simulation samples recorded 3,948 callback exchanges,
largest encoded message 1,133 bytes. Full-workload compatibility is unverified.

## Separate Mac VM and publication qualification

Authenticated manager discovery on November 23 selected
`local-data/runtime/gpt-catalog-88152dd-16g` under the OpenRSI space checkout.
Its manifest reports `aarch64`, 8 GiB RAM, one vCPU and 16 GiB scratch:

| Identity | SHA-256 |
| --- | --- |
| Image | `e6dacf4a8aca884bbdd8513380889e3448e0b43cd06d0808f216edc29ef4954d` |
| Runtime | `27502d070de5be6daf0a290fbf7ff5908451e03aff90a6e8d1b6366a73df5b45` |
| Manifest | `ff6809116df4ed5e24c8c150c2b939ea0548a41fb1187dbf502d1bdfe519939f` |

Filtered local evidence: `local/consensus-fast-selected-runtime.json`. This
observation is historical, not a current-runtime probe or an executed VM test.
The observed VM lacks protected stages and the unsigned-draft interface, and
does not meet the declared CPU/memory allocation. Docker authoring checks do not
qualify Mac attested execution.

The compressed publication limit remains 2 GiB; no fitting archive has been
demonstrated. Local checks use `--local-only` to avoid image exports while
retaining all grading stages. Upstream proof-object trust, compiler/runtime/ABI,
proof-to-executable correspondence, callback timing and unresolved redistribution
permissions remain open. No successful sample closes these gaps.
