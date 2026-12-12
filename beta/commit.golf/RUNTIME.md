# Runtime and verification

## Offline grading

The candidate stage applies the pinned source policy and builds the solution with
Lake. It emits a `CGP1` envelope with the bounds, three machine images, and a
streamed Lean export. The trusted scorer reads the envelope and independently
generates the artifact and challenge modules. The verifier compares the target
statements, checks their axiom dependencies, and replays the export in a fresh
Lean kernel. Only the scorer assigns a score. The candidate runs under the builder
UID, so its code can interfere with the builder's infrastructure exit reporting.

## Dependency image

The checker downloads and checksums the pinned Lean ZIP, Lake source archives,
and Mathlib cache listed in `dependency-lock.json` and `mathlib-cache.json.gz`.
The offline Docker build restores those files, rewrites Lake dependencies to
local paths, and requires `lake --no-build build Mathlib` to succeed. It compiles
the contract, contract tests, Lean exporter, Comparator library, and wrapper.
The prepared Lean path excludes generated challenge and candidate modules.

The `dhsorens/lean-sail@8d57a8b5` dependency blocks publication because its
licence is missing upstream. The pinned RISC-V dependency says its RV64 model has no Sail
dependency. The contract's RISC-V module imports only RV64 and Interpreter modules
from that dependency. The source recipe still retains the pinned Sail package.
[RISC-V build declaration](https://github.com/Verified-zkEVM/riscv-zkvm/blob/4634e41b229da4256e4a1f1688b94133fffa4af0/lakefile.toml#L31-L32)
[Contract imports](upstream/CommitGolf/Riscv.lean)

## Limits and check budget

| Stage | RAM | CPUs | Timeout |
| --- | ---: | ---: | ---: |
| Reference harness | 1 GiB | 1 | 5 minutes |
| Candidate build | 24 GiB | 2 | 4 hours |
| Scorer | 8 GiB | 2 | 30 minutes |

The envelope limit is 512 MiB, with at most 512 bytes for the bounds and 8 MiB for
the machine image manifest. The scorer reserves 1 GiB of memory and half its
timeout outside the verifier child. The verifier defaults to a data-segment
limit (`RLIMIT_DATA`) and raises its stack soft limit to 64 MiB when the hard
limit allows. It keeps a higher soft limit if one is already set.
`COMMIT_GOLF_RLIMIT_MODE=as` switches to an address-space limit.
`COMMIT_GOLF_MAX_EXPORT_BYTES` overrides the scorer's envelope limit in bytes
and accepts a positive integer.

The two-run fixture check took 42 m 38 s on Blacksmith. For other hosts, plan about
3.0–3.5 hours of Docker wall time. Use a Linux host with 24–32 GiB of RAM or more
and at least 4 CPUs. Plan for 35–40 GiB of free Docker disk.
The Lean 4.35.0 Linux ARM64 toolchain alone unpacks to about
4.4 GB before Mathlib and the other Lake packages. The checker has no scratch
disk quota.

```sh
uv run --locked python script/problem.py check beta/commit.golf \
  --runtime docker --local-only --output local/commit-golf-check
```

## Verification status

Local checks cover package validation, the offline Python suite, and the seeded
score-ceiling fault. The Python suite uses stub compiler and verifier processes.

Run the Lean-only wrapper self-test with the pinned `lean`, `lean4export`, and
`commit-golf-verify` binaries on `PATH`. It builds a minimal contract and uses no
Mathlib cache.

```sh
python3 beta/commit.golf/selftest_wrapper.py
```

### Blacksmith qualification

[Run 47633393056](https://github.com/Layr-Labs/openrsi-problems/actions/runs/47633393056)
passed on native `linux/amd64` Docker in 42 m 38 s with exit 0. The runner was
`blacksmith-16vcpu-ubuntu-2404` with 16 CPUs, 63,494 MiB RAM, 652,772 MiB free disk,
and Docker 28.0.4. The report recorded `passed: true` and `repeatability.passed: true`.
The exact source tree evaluated before this docs update had `source_sha256`
`68b4a604c0a03c99be707c7bcd1ae2f316b8bf583fce9cd3c199be6fed5c0bb4`.

Preparing dependencies took **429.68 s**, including the full
`Dependencies.Dockerfile` build. It built Lean 4.35.0 dependencies using 9,031
Mathlib `.ltar` archives and built `ToMathlib`, `VCVio`, `CompPoly`, `ArkLib`,
`RiscvZkvm.Rv64`, `RiscvZkvm.Rv64.Logic`, `RiscvZkvm.Interpreter`, `CommitGolf`,
`CommitGolfTests`, `lean4export`, `Comparator`, and `commit-golf-verify`.
The dependency image used 3.18 GiB for `/opt/lean`, 11.76 GiB for
`/opt/commit-golf-dependencies`, and 32.96 MiB for `/opt/commit-golf-template`.
Building the evaluator took **0.67 s**.

Each fixture passed both repetitions. Paired values list attempts 1 and 2 in
order. A dash indicates no measured peak for that stage.

| Fixture | Result | Wall time (s) | Candidate peak (MiB) | Scorer peak (MiB) | Score and upstream match |
| --- | --- | ---: | ---: | ---: | --- |
| `baseline` | PASS, `evaluated` | 190.40 / 191.71 | 1770.67 / 1762.23 | 690.55 / 686.79 | **405,449,900,236,800**, exact reset match |
| `step-09-tagged-128b-salt` | PASS, `evaluated` | 461.27 / 463.72 | 4643.43 / 4622.52 | 3336.38 / 3332.58 | **48,144,316,702,720**, exact [Step 9](https://github.com/Layr-Labs/commit.golf/commit/9c0d6ff) match ([PR #106](https://github.com/Layr-Labs/commit.golf/pull/106)) |
| `broken-certificate` | PASS, `invalid` (`candidate_build_failed`) | 8.88 / 9.00 | 692.10 / 685.04 | — | — |
| `disallowed-axiom` | PASS, `invalid` (`axiom_not_permitted`) | 21.47 / 21.57 | 856.14 / 855.95 | 684.00 / 684.10 | — |
| `unchecked-declaration` | PASS, `invalid` (`kernel_rejected`) | 26.31 / 26.57 | 885.26 / 885.39 | 685.74 / 685.34 | — |
| `artifact-mismatch` | PASS, `invalid` (`candidate_build_failed`) | 148.84 / 148.03 | 1748.43 / 1755.14 | — | — |
| `score-over-limit` | PASS, `invalid` (`candidate_build_failed`) | 1.62 / 1.65 | 346.23 / 346.30 | — | — |
| `missing-candidate` | PASS, `invalid` (`candidate_missing`) | unmeasured (host check, no container) | — | — | — |
| `reference-harness` | PASS, `evaluated` | 190.42 / 190.88 | 1769.64 / 1761.76 | 690.78 / 687.07 | **405,449,900,236,800**, exact reset match |

In [Run 47627628240](https://github.com/Layr-Labs/openrsi-problems/actions/runs/47627628240),
Cloudflare at `cache.mathlib.org` rejected the bare `Python-urllib/3.12`
User-Agent from `script/problem_check.py:48` with HTTP 403. The workflow
now pre-populates `--cache` with `User-Agent: openrsi-problem-check/1.0`.
The workflow checks each file's SHA-256, and `problem.py check` checks it again.

### ARM64 Lean-only probe

In a network-disabled `linux/aarch64` container with 2 GiB of RAM, 1 CPU, and
`LEAN_NUM_THREADS=1`, `lean4export@5a9a355d` compiled in 14 seconds (6 jobs) and
`Comparator@e3dcf308` compiled in 5 seconds (8 jobs). The wrapper build exited
with code 4 when Lake tried to update the missing `lean_wrapper/lean-toolchain`
and restart without Elan. The wrapper now has the upstream pin, and a unit test
checks the pin and the use of local paths for its Lake requirements. The pinned
ARM64 toolchain unpacked to 4.38 GB.

**Still not run**

- Full qualification on native ARM64 (`linux/arm64`).
- Attested Mac VM execution (`--runtime selected`).
- Published `package.tar` export against the 2 GiB publication cap. Uncompressed dependency directories total about 15.0 GiB (16.1 GB).
- Step 81 replay.
- Standalone `selftest_wrapper.py`.
