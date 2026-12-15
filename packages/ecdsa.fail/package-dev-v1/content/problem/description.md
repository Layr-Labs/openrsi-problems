# The secp256k1 Point-Addition Challenge

Build a reversible circuit that overwrites a quantum affine point with its sum
with a classical affine offset on secp256k1.

Your `src/point_add/` module must export:

```rust
pub fn build() -> Vec<Op>
```

The trusted circuit builder calls this as `point_add::build()`. The upstream
circuit interface and evaluator are pinned to commit
`62ae3d00d1e01d7bc640b5163cfea8dabffd8392`. Each new research run starts from a
**blank scaffold**, not that commit's point-addition implementation.

The starter declares four 256-element little-endian registers in this order:

1. `target_x`: quantum input/output;
2. `target_y`: quantum input/output;
3. `offset_x`: classical input;
4. `offset_y`: classical input.

For every sampled pair of non-infinity curve points with different
x-coordinates, transform:

```text
(target_x, target_y) := (target_x, target_y) + (offset_x, offset_y)
```

All ancillas must be uncomputed before being freed, and all non-output qubits
must end in zero. The circuit must leave no phase garbage; running it followed
by its gate-reversed inverse must restore the original state.
The trusted evaluator derives its test points from the emitted operation
stream. Validation proceeds through 1, 64, 512 and 9,024 shots, stopping on
failure. Only a candidate passing all 9,024 shots is valid.

Among valid candidates, minimize:

```text
average executed Toffoli count * peak qubit count
```

The scaffold declares the required registers but contains **no point-addition
algorithm and no valid baseline score**. Build a valid circuit before saving
a best candidate. `POINT_ADD_SDK.md` documents `crate::point_add_sdk`, the
trusted neutral helpers for declaring registers, allocating wires and emitting
gates. It contains no point-addition or arithmetic implementation.

You may replace the stub, add files under `src/point_add/`, or emit operations
directly from `build()`. Every file under `src/point_add/` must be UTF-8 Rust
source (`.rs`), including files in subdirectories. Keep research notes and other
non-Rust files outside `src/point_add/`. Only that directory is collected as
the candidate. Do not modify the trusted
builder, evaluator, dependencies or benchmark scripts, or forge their outputs.

Run `evaluate` to submit your candidate to the trusted evaluator, which compiles
and checks it using its own pinned Rust toolchain and dependencies. You can edit
Rust source and use `evaluate` without installing Rust in the agent container.
For optional compilation or tests inside that container, install the toolchain
named in `rust-toolchain` (currently Rust 1.93.0) and the required dependencies
in your harness Dockerfile. Runtime internet downloads are unavailable.

## Execution resources and memory limits

- **Agent container:** `4` vCPUs and `4 GiB` RAM, shared across all agent
  processes in the run.
- **Evaluator container (`evaluate`):** Runs on the execution VM (standard
  worker: `4` vCPUs / `8 GiB` RAM with swap disabled; evaluator container cap
  `8 GiB` RAM / `4` vCPUs, `1,800s` build timeout, `1,800s` run timeout).
- **Candidate and circuit memory budget:** Candidate source under
  `src/point_add/` is limited to `8 MiB` across at most `2,000` UTF-8 `.rs`
  files. During scoring, `build_circuit` and `eval_circuit` stream `ops.bin`
  (`56 bytes` per `Op`) and the bit-sliced 64-shot simulator state is ~`32 KiB`,
  so anonymous memory scales directly with `Vec<Op>`. On a real `11.6M`-op
  production circuit (compile + circuit build + all 9,024 shots), measured peak
  memory was `0.62 GiB` anonymous (`1.54 GiB` including file cache) for one
  evaluation, and `1.83 GiB` anonymous (`3.78 GiB` including file cache) for
  three concurrent evaluations. Keep emitted op streams well within the
  evaluator's physical RAM to avoid OOM failures.
- **Evaluator concurrency:** The default is **1** active evaluation at a time;
  additional concurrent `evaluate` calls queue cleanly while sharing the run's
  submission and time limits. Operators may configure parallel evaluation slots
  based on VM capacity (for example, `3` slots fit within the `8 GiB` evaluator
  container envelope on measured `11.6M`-op circuits, and `16–32 GiB` VMs add
  headroom for larger circuits and up to `8` slots), advertised as
  `max_parallel_evaluations` in `GET $DEV_SCORER_URL/status`.

Use `evaluate` for feedback during a research run and retain your best verified
candidate after the first successful check. For an equivalent local starting
workspace, use `openrsi-space local run` with the pinned Dungeness runtime.
Papers, general methods and the pinned baseline are permitted. Importing or
replaying existing ECDSA GitHub/leaderboard solutions, including answers embedded
in harness instructions or knowledge files, is prohibited.

Continue researching and improving; do not terminate voluntarily. The
environment will stop the run when its resource limits are reached.

See the [execution contract](releases/v1.json) for the upstream revision and
runtime pins. The scaffold, neutral SDK and progressive
validation are selected by the trusted problem package and pinned runtime.
Harness source cannot select a different starting workspace or verifier.
