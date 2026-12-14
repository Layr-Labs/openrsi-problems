# Runtime and verification

## Upstream materialization

The repository tracks only the OpenRSI adapter, trusted Python scorer helpers in
`verifier/`, negative test fixtures, and minimal overlays in `fixtures/`. Run
`develop.py` against a local `Layr-Labs/commit.golf` checkout containing the
revisions pinned in `upstream.lock.json` to materialize `upstream/`,
`SOURCES.json`, `content/workspace/`, `tests/baseline/`,
`tests/artifact-mismatch/`, `tests/score-over-limit/`,
`tests/disallowed-axiom/`, `tests/unchecked-declaration/`, and
`tests/step-09-tagged-128b-salt/`:

```sh
python3 beta/commit.golf/develop.py --upstream /path/to/commit.golf prepare
```

## Offline grading

The candidate stage applies the pinned source policy and builds the solution with
Lake. It emits a `CGP1` envelope with the bounds, three machine images, and a
streamed Lean export. The trusted scorer reads the envelope and independently
generates the artifact and challenge modules. The verifier compares the target
statements, checks their axiom dependencies, and replays the export in a fresh
Lean kernel. Only the scorer assigns a score. The candidate runs under the builder
UID, so its code can interfere with the builder's infrastructure exit reporting.

## Dependency image

The checker downloads and checksums the pinned Linux `amd64` Lean ZIP, Lake source
archives, and Mathlib cache listed in `dependency-lock.json` and `mathlib-cache.json.gz`.
The offline Docker build restores those files, rewrites Lake dependencies to
local paths, and requires `lake --no-build build Mathlib` to succeed. It compiles
the contract, contract tests, Lean exporter, Comparator library, trusted export
verifier (`commit-golf-verify`), and agent-side fast checker (`commit-golf-fastcheck`),
installs `/opt/commit-golf/check_fast.py` into the shared dependency image so solver
harnesses built `FROM ${OPENRSI_DEPENDENCIES}` can invoke it directly, and runs
`selftest_wrapper.py` offline at image-build time. Any pin bump touching
`verifier/Challenge.lean.in` must keep `lean_wrapper/FastCheck.lean` in sync and is
checked by `selftest_wrapper.py` during `Dependencies.Dockerfile` builds.
The prepared Lean path excludes generated challenge and candidate modules.

**Zero unlicensed dependencies:** The unused upstream `Sail` package is completely
excised from `dependency-lock.json`, `environment.json`, and materialized
`content/workspace/lake-manifest.json`. During offline preparation,
`prepare_dependencies.py` and `prepare_libraries.py` ignore `Sail` and strip the
`Sail` requirement, `RiscvZkvm.Sail`, `RiscvZkvm.Rv64.SailEquiv`, and `sail-import`
from the pinned `riscv-zkvm` copy, leaving only the Sail-free `RiscvZkvm.Rv64`,
`RiscvZkvm.Rv64.Logic`, and `RiscvZkvm.Interpreter` libraries.

## Fast incremental agent edit→check loop

Agents iterating on `submission/` can use `/opt/commit-golf/check_fast.py` against
the pre-baked contract and library `.olean`s:

```sh
python3 /opt/commit-golf/check_fast.py submission --cache-dir /tmp/commit-golf-fast-cache
python3 /opt/commit-golf/check_fast.py submission --cache-dir /tmp/commit-golf-fast-cache --mode full
```

`check_fast.py` maintains an incremental `.olean` cache keyed by transitive content
hash (one cached `.olean` per module name) for `CommitGolf.Artifact`, every
`CommitGolfCandidate/*.lean` module, and `Solution.olean` (protected by an exclusive
per-cache lock), compiling only dirty modules directly via parallel `lean`
invocations (bypassing Lake's trace walk over 3,365 immutable upstream modules).
In `--mode quick`, `commit-golf-fastcheck` elaborates `Solution.lean`, writes
`Solution.olean`, checks the `CommitGolf.Challenge` target types against `claim.json`
and `CommitGolf.Artifact`, and checks axiom dependencies (`propext`, `Quot.sound`,
`Classical.choice` only) in a single Lean process without a second `.olean` import
pass. Quick mode is an agent-side iteration precheck (not resistant to deliberate
contract shadowing or metaprogramming bypasses); it reports `status: "fast_checked"`
and never replaces final scoring. `--mode full` reuses the cached `Solution.olean`
(`solution_rebuilt=0`) and runs the exact `lean4export` + `score.py` fresh Lean
kernel replay.

## Limits and check budget

| Stage | RAM | CPUs | Timeout |
| --- | ---: | ---: | ---: |
| Reference harness | 1 GiB | 1 | 5 minutes |
| Candidate build | 24 GiB | 2 | 4 hours |
| Scorer | 8 GiB | 2 | 30 minutes |

Hosted solver runs declare `runtime` in `environment.json` on `vm_tier: "memory-large"`
(32 vCPUs, 256 GiB host envelope): a 16-CPU / 64 GiB RAM / 32 GiB storage workspace
for parallel `check_fast.py` Lean compilation, up to 4 parallel evaluation slots
(`65,536 + 4 × 24,576 + 2,048 = 165,888 MiB <= 262,144 MiB` and `16 + 4 × 2 = 24 <= 32`
vCPUs), and up to 16 parallel model requests.

The target platform is Linux `amd64`. The envelope limit is 512 MiB, with at most
512 bytes for the bounds and 8 MiB for the machine image manifest. The scorer
reserves 1 GiB of memory and half its timeout outside the verifier child. The
verifier applies a data-segment limit (`RLIMIT_DATA`) and raises its stack soft
limit to 64 MiB when the hard limit allows, keeping a higher soft limit if one is
already set.

```sh
uv run --locked python beta/commit.golf/develop.py --upstream /path/to/commit.golf check \
  --runtime docker --local-only --no-register --output local/commit-golf-check
```

## Verification status

Local checks cover `script/pinned_source.py` and `develop.py` materialization, package
validation, the offline Python suite (including Sail excision, `prune_riscv_sail`,
and `check_fast.py` DAG caching tests), and the seeded score-ceiling and
fast-cache invalidation faults.

Run the Lean-only wrapper self-test with the pinned `lean`, `lean4export`,
`commit-golf-verify`, and `commit-golf-fastcheck` binaries on `PATH`:

```sh
python3 beta/commit.golf/selftest_wrapper.py
```

### Linux `amd64` Farmshare qualification (0 `Sail`, Lean 4.35.0)

Verified natively on Linux `x86_64` compute nodes (Ubuntu 24.04, 8 CPUs / 32–48 GiB
RAM, Lean 4.35.0, 24 Sail-free Lake packages + 9,031 Mathlib cache `.ltar` artifacts):

- `prepare_dependencies.py`: **280.21 s** (installed `amd64` Lean 4.35.0, 24 sources, 9,031 `.ltar`s; 0 `Sail`).
- `prepare_libraries.py`: **1,327.75 s** (6,672 Lake jobs + `lean4export` + `Comparator` + `commit-golf-verify`; `commit-golf-fastcheck` built in **6.47 s**).
- `selftest_wrapper.py`: **PASSED** all 9 verifier cases (`valid`, `statement`, `axiom`, `sorry`, `kernel`, `truncated`, `exponent`, `nesting`, `oversize`) in **26.05 s** (peak RSS 1,598 MiB). `Dependencies.Dockerfile` runs `selftest_wrapper.py` (including the 4 `commit-golf-fastcheck` agreement cases added afterward) on every Linux `amd64` Docker dependency build.

#### Profiled before vs. after edit→check timings (Linux `x86_64`)

Warm Lake numbers below sum the measured Farmshare components for an in-place Lake
staging directory (`~8.0 s` warm `lake build` trace walk over 3,365 upstream modules +
`lean --profile Solution.lean` at `8.81 s` on `baseline` / `6.10 s` on `step-09` when
`Solution.lean` is dirty + `commit-golf-fastcheck` at `11.98 s` / `12.18 s`). Because
`upstream/lakefile.lean` has no root `CommitGolfCandidate.lean` target, `lake build Solution`
elaborates `Solution.lean` once in Lake and a second time in `commit-golf-fastcheck`.

| Fixture & scenario | Cold full check (`build.py` + `score.py`) | Warm `lake build` + `fastcheck` | `check_fast --mode quick` | `check_fast --mode full` (warm) | Speedup (quick vs. warm Lake / cold) | Exact score / status |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `baseline` (81 modules) — edit `Solution.lean` | 436.3 s (`lake build` 333.2 s, `export` 17.0 s, `score` 86.0 s) | ~28.8 s (`8.0 + 8.81 + 11.98`) | **12.29 s** | **109.43 s** (`solution_rebuilt=0`) | **2.3× / 35.5×** | **405,449,900,236,800** (`evaluated`) |
| `baseline` — edit 1 leaf module (`Budgets.lean`) | 436.3 s | ~39.0 s (`8.0 + 10.16 + 8.81 + 11.95`) | **22.43 s** | — | **1.7× / 19.5×** | **405,449,900,236,800** |
| `baseline` — warm no-op cache hit | 436.3 s | ~20.0 s (`8.0 + 11.98`) | **0.34 s** | — | **58.8× / 1,283×** | **405,449,900,236,800** |
| `step-09-tagged-128b-salt` (272 modules) — edit `Solution.lean` | 976.4 s (`lake build` 719.2 s, `export` 17.0 s, `score` 240.3 s) | ~26.3 s (`8.0 + 6.10 + 12.18`) | **13.17 s** | **237.35 s** (`solution_rebuilt=0`) | **2.0× / 74.1×** | **48,144,316,702,720** (`evaluated`) |
| `step-09-tagged-128b-salt` — edit 1 module (4 dirty transitive) | 976.4 s | ~83.8 s (`8.0 + 59.12 + 6.10 + 10.63`) | **70.75 s** | — | **1.2× / 13.8×** | **48,144,316,702,720** |
| `step-09-tagged-128b-salt` — warm no-op cache hit | 976.4 s | ~20.2 s (`8.0 + 12.18`) | **1.07 s** | — | **18.9× / 911×** | **48,144,316,702,720** |

### Prior Blacksmith qualification (before Sail excision)

[Run 47633393056](https://github.com/Layr-Labs/openrsi-problems/actions/runs/47633393056)
passed on native `linux/amd64` Docker (`blacksmith-16vcpu-ubuntu-2404`, 16 CPUs,
63,494 MiB RAM) in 42 m 38 s with exit 0 (`baseline` 190.4 s, `step-09` 461.3 s,
all 5 negative fixtures rejected identically across 2 repetitions).

**Still not run**

- Step 81 replay.
- Docker re-qualification on a Linux `amd64` host after Sail excision.
