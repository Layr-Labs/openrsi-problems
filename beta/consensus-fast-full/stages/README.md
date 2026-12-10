# Protected-stage evaluator adapter

Uses the Docker authoring API to keep candidate execution separate from trusted
scoring. The original pinned upstream files remain unchanged. See the
[historical v2 check reports](../../../docs/drafts/consensus-fast-full/README.md)
and [runtime requirements](../RUNTIME.md) for qualification limits.

## Stage boundaries

| Stage | Inputs | Exported data |
| --- | --- | --- |
| proof | Original source envelope | Candidate `.olean`/`.olean.server`/`.olean.private` files only |
| audit | Candidate `.olean` data and scorer-computed module list | `replay.json` and kernel-regenerated `Adapter.c` |
| extract | `Adapter.c`, scorer-computed trusted module inventory, provenance | Bounded C package (immutable organizer/dependency C + regenerated `Adapter.c`) |
| compile | Validated C package | One native protocol library (with profile `--memoize` symbols) |
| protocol | Native library | Callback responses only |

`lean_stage.py` runs fixed operations in fresh protected containers. In `audit`,
candidate `.olean` files are **not** placed on `LEAN_PATH`; upstream
`verifier/Replay.lean` reads them strictly as data, replays all safe kernel
declarations against the immutable organizer/dependency environment, checks all
five required audit reports, and emits `Adapter.c` directly from the replayed
kernel declarations. `extract` runs `--no-build` against the immutable template
and pinned dependencies without ever seeing candidate sources or candidate build
trees. The scorer independently validates replay metadata, trusted module
ownership, `simulator/ORGANIZER_C.json` organizer C pins, dependency C byte
identities, exports (`sim_session_new` in `ConsensusSim.Adapter`, the other 16
in `ConsensusSim.Runtime`), and all stage outcomes. Exit codes 125–127 remain
infrastructure failures.

`protocol_worker.c` is the only adapter binary linked with the original native
loader (`driver.c` and `toy_builtin.c`). It lives in the protected worker and
supports both primary and shadow protocol instances. `proxy.c` replaces that
driver in the trusted simulator and stubs local host-spawning entry points to
abort if ever called. `build_adapter.py` keeps the upstream runner's scenario
construction and execution code, excludes its native loader, and checks the
trusted binary's imports with `nm`. Scenario state, one-way/keyed seed
derivation, decoy faulty-set assignments, adversary logic, network queues,
external-validity checks, commit timestamps, resource accounting, one-hop floor
checks, and 40/20/20/20 worst-decoy aggregation remain trusted.

`wire.h` validates length-prefixed integers, byte strings and action lists. The
trusted decoder reconstructs primitive counts and ABI counts; the protocol cannot
supply costs, timestamps, scores or adversary masks. Callback handlers cannot emit
poll-only actions. The Python adapter carries these fields as base64 JSON using
the platform SDK; it supplies neither another sandbox nor another network service.

## Limits and remaining qualification

An 8 MiB message carries at most 6 MiB minus 256 bytes of callback fields. This
fits individual upstream 1 MiB payloads, but a batch of many actions can exceed
that ceiling. Each protocol session permits at most 1,000,000 exchanges and
1 GiB output. These development runtime ceilings can reject larger candidate
workloads even when the baseline fits. They do not change the latency formula.

The original native driver's 5-second per-call watchdog remains in the worker;
a compromised native worker could bypass it, and OpenRSI isolates candidate
execution per run in a protected stage container rather than spawning per-node
seccomp-BPF hosts inside the worker. The platform independently enforces the
outer 600-second stage deadline. The trusted scorer rejects a whole scenario
that exceeds the profile's 1,500-second deadline (`scenario_timeout_s`),
checking between SDK exchanges so it never interrupts an outstanding request.
Cleanup can therefore lag the scenario deadline while a bounded exchange
completes. Transport time is excluded from simulated costs but consumes the
scenario wall deadline. These differences remain verification gaps.

Kernel replay and organizer C origin checks eliminate candidate-built `.c` files
and imported candidate extensions, but the Lean compiler, kernel-derived
recursor translation, native C compiler, and Lean runtime remain trusted. Those
upstream limitations remain in `environment.json` and `RUNTIME.md`.
