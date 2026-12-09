# ECDSA stateless candidate evaluation sidecar

The `/score` sidecar runs behind Dungeness's `gateway` (`/evaluator/status` and
`/evaluator/score`) on `problem_internal` without access to `agent_internal`,
`/var/lib/testbed/usage`, or `.event-token`. It supports
`MAX_PARALLEL_EVALUATIONS=1..3` (default **1**), an operator/runtime setting
rather than a candidate parameter. With three slots, three agents in the same
harness run can evaluate concurrently; later requests wait for a slot. Each HTTP
request receives its own score, metrics, and candidate hashes, even when
requests finish out of order.

Run state—submission budgets, best-score tracking, monotonic `evaluation.completed`
ledger sequencing, and atomic `usage/passing-candidates/<sha256>.json`
persistence—is owned exclusively by the Dungeness gateway. The sidecar declares
`SIDECAR_CONTRACT = "stateless-evaluator-v1"` and reports
`{"status": "ok", "contract": "stateless-evaluator-v1"}` on `GET /healthz`. When
`status == "ok"`, it returns the validated UTF-8 source map in-band as
`retained_candidate` (serialized as compact raw UTF-8 JSON and hashed in
relative-POSIX path string order), which the gateway verifies against
`candidate_sha256`, persists atomically, and strips before returning the public
response to the agent.

Each attempt uses a private temporary build directory and a distinct
unprivileged UID/GID. Submitted source snapshots remain root-owned. Malformed
archives fail before acquiring a grading slot so the gateway refunds the
attempt. Failed or timed-out grading releases the slot, and candidate processes
(including detached descendants) are killed. The Linux evaluator requires pidfd
support (kernel 5.3+), Python 3.11+ and util-linux `prlimit`; the existing
Debian-based image supplies the userspace dependencies.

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
or client pins. Build and qualify a new evaluator/runtime paired with a
`gateway-mediated-evaluator-v1` Dungeness runtime, pass the operator setting
through its trusted configuration, and update the client/server pins together.
Record any required release identity changes through the normal release process.
The historical `experiment-bin` evaluator is unchanged.

## Tests

`make check` includes HTTP tests for overlap, queued fourth requests, out-of-order
responses, in-band `retained_candidate` digest integrity, malformed input,
screening rejection, failure recovery, absence of run-ledger state, and the
memory guard. `make verify PROVE=1` additionally runs
`verify/ecdsa_process_tests.py` in a required isolated root Docker container,
with no network, a read-only source mount, 2 GiB memory and 128 PIDs. It tests
distinct-UID workspace isolation and detached-process cleanup, including
timeout. Failures block verification; these tests are not silently skipped or
added to the permitted-skip list.

The process tests use tiny synthetic benchmark scripts. They do not qualify
Rust circuit throughput or memory consumption for deployment.
