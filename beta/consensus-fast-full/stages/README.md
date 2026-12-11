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
loader (`driver.c`, `confine.c`, and `toy_builtin.c`). On Linux it installs
upstream's two-phase seccomp-BPF filter (`confine_prepare` before `dlopen` and
`confine_enter` via `protocol_lib_open_hooked` before candidate code runs) so
each worker subprocess cannot open files, create sockets/pipes/processes, or
signal other processes. It supports both primary and shadow protocol instances.
To keep 84-run IPC latency within the 1,500-second scenario budget, `score.py`
and `protocol.py` multiplex all 21 decoys of a scenario in wave batches over
one protected `protocol` session, running each decoy in its own confined
`protocol-worker` subprocess across the stage's 4 CPUs. `proxy.c` replaces that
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

An 8 MiB message carries at most 6 MiB minus 256 bytes of callback fields
(minus 64 bytes per slot in batched per-scenario exchanges). This fits individual
upstream 1 MiB payloads, though larger action batches or concurrent multi-decoy
megabyte payloads can exceed that ceiling. Each per-scenario protocol session
permits at most 1,000,000 exchanges and 1 GiB output. These development runtime
ceilings can reject larger candidate workloads even when the baseline fits.
They do not change the latency formula.

The original native driver's 5-second per-call watchdog remains in each
`protocol-worker` subprocess; a compromised native worker could bypass it, and
while each decoy subprocess is confined by Linux seccomp-BPF (`confine.c`), all
21 decoys of a scenario share one protected `protocol` container rather than
separate containers or per-node hosts. The platform independently enforces the
outer 1,500-second stage deadline (`scenario_timeout_s`). The trusted scorer
also rejects a whole scenario that exceeds 1,500 seconds, checking between SDK
exchanges so it never interrupts an outstanding request. Cleanup can therefore
lag the scenario deadline while a bounded exchange completes. Transport time is
excluded from simulated costs but consumes the scenario wall deadline. These
differences remain verification gaps.

Kernel replay and organizer C origin checks eliminate candidate-built `.c` files
and imported candidate extensions, but the Lean compiler, kernel-derived
recursor translation, native C compiler, and Lean runtime remain trusted. Those
upstream limitations remain in `environment.json` and `RUNTIME.md`.
