# ECDSA stateless candidate evaluation sidecar

The `/score` sidecar runs behind Dungeness's `gateway` (`/evaluator/status` and
`/evaluator/score`) on `problem_internal` without access to `agent_internal`,
`/var/lib/testbed/usage`, or `.event-token`. It supports
`MAX_PARALLEL_EVALUATIONS=1..16` (default **1**), an operator/runtime setting
rather than a candidate parameter. Multiple agents in the same harness run can
evaluate concurrently up to the configured slot count; excess requests wait for
a slot. Each HTTP request receives its own score, metrics, and candidate hashes,
even when requests finish out of order.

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
(including detached descendants) are killed. When `MAX_PARALLEL_EVALUATIONS > 1`,
`serve.py` bounds per-slot Cargo parallelism (`CARGO_BUILD_JOBS = max(1, nproc // slots)`)
so concurrent Rust compiles do not multiply RSS or thrash vCPUs. The Linux
evaluator requires pidfd support (kernel 5.3+), Python 3.11+ and util-linux
`prlimit`; the existing Debian-based image supplies the userspace dependencies.

## Memory accounting and VM sizing

With `low-memory-ops-streaming.patch` applied, physical RAM per evaluation slot
is much smaller than the per-process virtual address space ceiling:

- **Rust compilation (`cargo build --release`):** `~0.4–0.7 GiB` peak RSS
  (though `rustc` and glibc thread arenas map several GiB of *virtual* address
  space, so `prlimit --as` / `MEMORY_LIMIT_BYTES` remains a virtual-space cap
  separate from physical RSS).
- **Circuit generation (`build_circuit`):** streams `56 bytes/op` to `ops.bin`
  via `BufWriter`; peak RSS is `Vec<Op>` (`~0.55 GiB` per `10M` ops;
  `~1.3–2.0 GiB` for typical `25M`-op secp256k1 circuits, including `Vec`
  reallocation spikes).
- **Simulation (`eval_circuit`, 9,024 shots):** bit-sliced 64 shots at a time
  (`8 bytes` per qubit/bit ≈ `32 KiB` simulator state) plus exact preallocated
  `Vec<Op>` (`56 bytes × N_ops`).

Accordingly, `validate_parallel_resources()` checks container cgroup memory
against **`SLOT_MEMORY_BYTES`** (default **`2.5 GiB`** physical RSS per slot,
not `MEMORY_LIMIT_BYTES` `RLIMIT_AS`):

```text
required container RAM = MAX_PARALLEL_EVALUATIONS * SLOT_MEMORY_BYTES + 512 MiB
```

Reserving `~2.5–4.5 GiB` on a swap-disabled VM for host OS, Docker, `gateway`,
and the `4 GiB`-capped agent container:

| Execution VM | vCPU / RAM | Usable `dev-scorer` RAM | Recommended `MAX_PARALLEL_EVALUATIONS` | Minimum container cap (`2.5 GiB`/slot + `512 MiB`) |
| --- | --- | --- | --- | --- |
| `c7i.xlarge` *(current)* | 4 vCPU / 8 GiB | `~3.5–5.5 GiB` | **1** *(default)* | single-slot (`8 GiB` container limit, overcommitted with 4 GiB agent) |
| `c7i.2xlarge` | 8 vCPU / 16 GiB | `~10–11 GiB` | **3** | `8.0 GiB` |
| `c7i.4xlarge` | 16 vCPU / 32 GiB | `~24–26 GiB` | **8** | `20.5 GiB` |
| `c7i.8xlarge` | 32 vCPU / 64 GiB | `~56 GiB` | **8–16** | `20.5–40.5 GiB` |

Do not enable `MAX_PARALLEL_EVALUATIONS > 1` on an `8 GiB / 4 vCPU` `c7i.xlarge`
instance without accepting OOM risk when the agent and multiple large circuits
peak together. Build and qualify a new evaluator/runtime paired with a
`gateway-mediated-evaluator-v1` Dungeness runtime, pass the operator setting
through its trusted configuration, and update client/server pins together.
The historical `experiment-bin` evaluator is unchanged.

## Tests

`make check` includes HTTP tests for overlap, queued fourth requests, out-of-order
responses, in-band `retained_candidate` digest integrity, malformed input,
screening rejection, failure recovery, absence of run-ledger state, `CARGO_BUILD_JOBS`
division, and the physical per-slot memory guard. `make verify PROVE=1`
additionally runs `verify/ecdsa_process_tests.py` in a required isolated root
Docker container, with no network, a read-only source mount, 2 GiB memory and
128 PIDs. It tests distinct-UID workspace isolation and detached-process cleanup,
including timeout. Failures block verification; these tests are not silently
skipped or added to the permitted-skip list.

The process tests use tiny synthetic benchmark scripts. They do not qualify
Rust circuit throughput or memory consumption for deployment.
