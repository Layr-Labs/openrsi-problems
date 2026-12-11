# Runtime requirements

The evaluator requires Linux Docker with
`isolated-candidate-subprocess-v1`, initial workspace support and offline
candidate preparation/scoring. It supports ARM64 and AMD64 toolchains.
[Retained check reports](../../docs/drafts/consensus-fast-full/README.md)
record historical v2 checks and distinguish native and emulated execution.

`build.py` seals bounded Lean source into JSON. `score.py` orchestrates five
[protected stages](stages/README.md). Candidate native code runs in the protocol
worker; trusted simulator state and scoring remain outside it. Prepared
dependencies and organizer C files are immutable to candidate stages. Evaluation
installs no packages.

## Limits

[`environment.json`](environment.json) is authoritative. It declares hosted
`"runtime": {"vm_tier": "large"}` (8 vCPUs / 32 GiB host envelope, fitting the
1 CPU / 512 MiB workspace, one 5 CPU / 12,288 MiB evaluator slot, and 2,048 MiB
host overhead = 5 CPUs / 14,848 MiB). On hosted `openrsi-space-verifier`,
`consensus-fast-full` is intended to run with opt-in interactive `/evaluate`
(`interactive_evaluation: true`) grading against public dev seeds (when
`CONSENSUS_SEED_KEY` is absent) within that 1-slot `large` budget; final
grading remains an independent pass after the harness exits. The largest protected
stage allocation is 10 GiB RAM and four CPUs. The trusted scorer has a
12,000-second deadline; individual proof (1,800s), audit/replay (900s),
extraction (1,250s), compilation (1,200s), and protocol (1,500s per scenario,
multiplexing all 21 decoys across seccomp-BPF-confined worker subprocesses)
stages have separate limits. The 16 GiB free-disk preflight is an allowance,
not an enforced scratch quota.

Protocol sessions allow 8 MiB JSON messages, 1,000,000 exchanges and 1 GiB total
output. Baseline measurements do not establish that every candidate fits these
additional runtime ceilings. Transport consumes wall time but contributes no
simulated latency.

## Qualification gaps

- Docker authoring checks do not qualify Mac attested execution. The Mac runtime
  assessed during development lacked this protected-stage API; a selected VM
  needs its own integration and resource checks.
- AMD64 has been exercised only under emulation on ARM64 in earlier v2 checks,
  not on native x86 hardware; fresh v5 Docker checks on ARM64 and AMD64 are
  required to qualify this upgrade.
- Publication export and the 2 GiB compressed-package limit are unqualified.
  Use `--local-only` during development to avoid exporting large images.
- Upstream v5 kernel replay (`verifier/Replay.lean`) eliminates candidate-built
  `.c` files and imported candidate extensions, but the Lean compiler,
  kernel-derived recursor translation, native C compiler, and Lean runtime
  remain trusted. The worker's per-callback watchdog is not independently
  trusted, and all 21 decoys of a scenario share one protected `protocol`
  container in separate Linux seccomp-BPF-confined (`confine.c`)
  `protocol-worker` subprocesses rather than 21 separate containers or per-node
  hosts; the platform enforces the outer 1,500-second stage deadline. See the
  adapter's timing explanation.
- Although the upstream repository (`Layr-Labs/consensus-fast-public`) is
  public, it has no LICENSE/COPYING/NOTICE file and imported formalization and
  simulator licenses remain unverified. Successful tests do not authorize
  publication.
