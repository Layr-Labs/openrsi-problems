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

## Measured memory footprint (December 9, 2026)

Earlier estimates multiplied the `32 GiB` virtual-address-space ceiling
(`prlimit --as`) by three (`96.5 GiB`); that number was not based on measured
physical memory.

Replaying a retained production circuit from evaluation
`1623e306-55cd-40b3-aa69-2cf509592bb2` (**11,610,514 operations**, verified
score **1,467,874,864**) with real Rust compilation, circuit generation, and all
9,024 verification shots produced:

| Measurement | One evaluation | Three concurrent evaluations |
| --- | ---: | ---: |
| Peak container memory, including file cache | 1.54 GiB | 3.78 GiB total |
| Peak anonymous memory | 0.62 GiB | 1.83 GiB total |
| Time until all evaluations completed | 49 seconds | 82 seconds |
| Successful evaluations | 1/1 | 3/3 |
| OOM events | 0 | 0 |

With `low-memory-ops-streaming.patch` applied, `Simulator` state is ~`32 KiB`
(64-shot bit-sliced) and `ops.bin` streams at `56 bytes/op` (`11.61M × 56 B ≈ 0.606 GiB`),
so anonymous memory scales linearly with op count (`0.62 GiB` → `1.83 GiB` for
3 concurrent slots), while file cache (`ops.bin` and Cargo artifacts) is
reclaimable by the kernel under memory pressure.

## Capacity guard and VM sizing

`validate_parallel_resources()` checks the container's cgroup memory limit
against **`SLOT_MEMORY_BYTES`** (default **`2 GiB`** per slot, separate from
`MEMORY_LIMIT_BYTES` which sets `prlimit --as` virtual address space):

```text
required container RAM = MAX_PARALLEL_EVALUATIONS * SLOT_MEMORY_BYTES + 512 MiB
```

- **Default `2 GiB`/slot** provides ~`3.2×` headroom over the measured `0.62 GiB`
  peak anonymous memory (~`1.6×` over the `1.26 GiB`/slot average including file
  cache) for larger or less-optimized circuits.
- **Startup guard vs. per-slot OOM isolation:** `SLOT_MEMORY_BYTES` is an
  operator admission check against container capacity, not a per-slot cgroup
  memory firewall; `MEMORY_LIMIT_BYTES` (`prlimit --as`) remains the per-process
  virtual-space cap, so a single runaway candidate allocating far more than
  `SLOT_MEMORY_BYTES` can still hit the container memory limit unless each slot
  runs in its own memory cgroup or container.

Reserving host RAM on a swap-disabled VM for OS, Docker, `gateway`, and the
`4 GiB`-capped agent container:

| Execution VM | vCPU / RAM | Minimum `dev-scorer` container cap (`2 GiB`/slot + `512 MiB`) | Practical `MAX_PARALLEL_EVALUATIONS` | Notes |
| --- | --- | --- | --- | --- |
| `c7i.xlarge` *(current)* | 4 vCPU / 8 GiB | `6.5 GiB` for 3 slots *(fits existing `8 GiB` container limit)* | **1** *(default)*; **2–3** if agent stays lightweight (`< 2 GiB`) and circuits stay ~`10–15M` ops | 3 concurrent 11.6M-op evals used `1.83 GiB` anon (`3.78 GiB` incl. cache); host OOM risk remains if the agent uses its full `4 GiB` cap simultaneously with larger circuits. |
| `c7i.2xlarge` | 8 vCPU / 16 GiB | `6.5 GiB` (`3` slots) – `8.5 GiB` (`4` slots) | **3–4** | Non-overcommitted headroom for 3–4 concurrent slots alongside a full `4 GiB` agent. |
| `c7i.4xlarge` | 16 vCPU / 32 GiB | `16.5 GiB` (`8` slots) | **8** | Supports 8 concurrent evaluations (`2 vCPU`/slot) with room for larger circuits. |
| `c7i.8xlarge` | 32 vCPU / 64 GiB | `16.5–32.5 GiB` (`8–16` slots) | **8–16** | High headroom for large unoptimized circuits. |

Build and qualify a new evaluator/runtime paired with a
`gateway-mediated-evaluator-v1` Dungeness runtime, pass operator settings
through trusted configuration, and update client/server pins together.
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

The process tests use tiny synthetic benchmark scripts. Real-circuit memory and
timing numbers above come from replaying production evaluation
`1623e306-55cd-40b3-aa69-2cf509592bb2`.
