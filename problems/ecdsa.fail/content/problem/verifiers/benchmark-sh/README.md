# ECDSA candidate evaluation concurrency

The `/score` sidecar supports `MAX_PARALLEL_EVALUATIONS=1..3` (default **1**).
This is an operator/runtime setting, not a candidate parameter. With three slots,
three agents in the same harness run can evaluate concurrently; later requests
wait for a slot. Each HTTP request receives its own score, evaluation ID and
candidate hashes, even when requests finish out of order. All agents still share
the run's submission, model-credit and research-time limits.

Each attempt uses a private build directory and a distinct unprivileged UID/GID.
Submitted source snapshots remain root-owned. Short locks protect submission
accounting, best-score updates and retained events; compilation and simulation
run outside that lock. Passing candidates are retained by content hash.
Malformed archives do not consume attempts. Failed or timed-out grading releases
the slot, and candidate processes (including detached descendants) are killed.
The Linux evaluator requires pidfd support (kernel 5.3+), Python 3.11+ and util-linux
`prlimit`; the existing Debian-based image supplies the userspace dependencies.

## Capacity and rollout

Do not enable three slots on the existing worker just by changing an environment
variable. The sidecar must have an explicit container memory limit covering
`MAX_PARALLEL_EVALUATIONS * MEMORY_LIMIT_BYTES + 512 MiB`; otherwise parallel
startup fails. `MEMORY_LIMIT_BYTES` remains 32 GiB per process by default, so
three slots require at least **96.5 GiB** allocated to the evaluator, plus separate
capacity for the harness, gateway and host. A lower per-evaluation bound needs
qualification with representative circuits. Aggregate CPU and process limits
remain enforced by the container; three slots do not promise a threefold speedup.

This source change does not modify previously published releases, active workers
or client pins. Build and qualify a new evaluator/runtime, pass the operator
setting through its trusted sidecar configuration, and update the client/server
pins together. Record any required release identity changes through the normal
release process. The historical `experiment-bin` evaluator is unchanged.

## Tests

`make check` includes HTTP tests for overlap, queued fourth requests, out-of-order
responses, shared submission limits, malformed input, failure recovery and the
memory guard. `make verify PROVE=1` additionally runs `verify/ecdsa_process_tests.py`
in a required isolated root Docker container, with no network, a read-only source
mount, 2 GiB memory and 128 PIDs. It tests distinct-UID workspace isolation and
detached-process cleanup, including timeout. Failures block verification; these
tests are not silently skipped or added to the permitted-skip list.

The process tests use tiny synthetic benchmark scripts. They do not qualify
Rust circuit throughput or memory consumption for deployment.
