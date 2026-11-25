# Protected-stage evaluator adapter

Implemented against the local Docker authoring API. **Not yet qualified by a
real Lean build or baseline evaluation.** The released Mac attested runtime does
not implement this API. The original pinned upstream files remain unchanged.

## Stage boundaries

| Stage | Inputs | Exported data |
| --- | --- | --- |
| proof | Original source envelope | Candidate and fixed-adapter import artifacts only |
| audit | Selected import artifacts | Exit outcome and diagnostic log |
| extract | Original source envelope again | Bounded generated C package |
| compile | Validated C package | One native protocol library |
| protocol | Native library | Callback responses only |

`lean_stage.py` runs fixed operations in fresh protected containers. The proof
project is not reused by extraction. Audit searches immutable, independently
prepared framework/auditor libraries before candidate imports; complete generated
build trees never overlay these trusted paths. Only `/work` exports cross stages.
The scorer independently validates source bindings, package bounds, hashes,
exports, and all stage outcomes. Exit codes 125–127 remain infrastructure failures.

`protocol_worker.c` is the only adapter binary linked with the original native
loader. It lives in the protected worker and supports both primary and shadow
protocol instances. `proxy.c` replaces that driver in the trusted simulator.
`build_adapter.py` keeps the upstream runner's scenario construction and execution
code, excludes its native loader, and checks the trusted binary's imports with
`nm`. Scenario state, randomness, adversary logic, network queues, validity checks,
commit timestamps, resource accounting and aggregation remain trusted.

`wire.h` validates length-prefixed integers, byte strings and action lists. The
trusted decoder reconstructs primitive counts and ABI counts; the protocol cannot
supply costs, timestamps, scores or adversary masks. Callback handlers cannot emit
poll-only actions. The Python adapter carries these fields as base64 JSON using
the platform SDK; it supplies neither another sandbox nor another network service.

## Limits and remaining qualification

An 8 MiB message carries at most 6 MiB minus 256 bytes of callback fields. This
fits individual upstream 1 MiB payloads, but a batch of many actions can exceed
that ceiling. Each protocol session permits at most 1,000,000 exchanges and
1 GiB output. These development runtime ceilings must be measured against all
33 real executions. They are not changes to the integer latency formula.

The original native driver's 5-second per-call watchdog remains in the worker;
a compromised native worker could bypass it. The platform independently enforces
the outer 600-second stage deadline. The trusted scorer rejects a whole scenario
that exceeds 600 seconds, checking between SDK exchanges so it never interrupts
an outstanding request. Cleanup can therefore lag the scenario deadline while a
bounded exchange completes. Transport time is excluded from simulated costs but
consumes the scenario wall deadline. These differences remain verification gaps.

Isolation does not establish independent kernel replay of imported candidate
objects or proof-to-executable correspondence. Those upstream limitations remain
in `environment.json` and `RUNTIME.md`. The full baseline, invalid-certificate
and fresh-repeat Docker checks have not run successfully; 61,459,150 ns is only
the pinned upstream expectation. Host parser tests are not runtime qualification.
