# Problem preparation and delivery contract v1

Participants submit **harnesses**. A harness writes a **candidate**. A
publisher-owned evaluator computes the authoritative result. Problem authors
supply source and dependency recipes; OpenRSI supplies the supported execution
boundaries. A problem must not implement a replacement sandbox inside its scorer.

This contract is problem-independent. Lean toolchains, simulation scenarios,
random seeds, certificates and aggregation rules belong in individual packages.
The addition-chain example exercises the preparation path; Echo 42 remains a
small example without a separate dependency image.

## Local development

Use direct Docker builds while developing a problem:

```sh
uv run --locked python script/problem.py check problems/my-problem \
  --runtime docker --local-only
uv run --locked python script/problem.py run-draft problems/my-problem
```

These commands retain source identities, results and logs without exporting
publication archives. They require no Mac app or VM. A passing local report is
review evidence, not a publishable package or attestation qualification. For
metered local harness runs (with optional interactive `/evaluate`) against a
local `openrsi-problem-v1` directory, `openrsi-space local run --problem-dir`
delegates container execution to `dungeness run-package` (recording
`evidence: "local-development"` only).

## Publication preparation

From the repository root, with Python 3.11+ and the locked dependencies installed:

```sh
uv run --locked python script/problem.py check problems/my-problem --runtime selected
```

`selected` reads the existing manager at `http://127.0.0.1:8000`. Set `--manager`
for another loopback port, or `--mac-config PATH` / `OPENRSI_MAC_CONFIG` to read
the selected VM directly. It never starts an attested run, submits results,
changes configuration or signs a package.

**Current limitation:** the released Mac VM accepts only publisher-signed
packages and has no unsigned-draft check endpoint. The command records the
selected image/runtime identity and returns `unsupported_runtime`. It does not
replace the VM with Docker or claim VM qualification. Unknown architecture or
limits remain unknown. Testing arbitrary unsigned drafts inside that VM needs a
separate supported runtime interface; an operator-published test release is the
existing integration route.

For actual, explicitly scoped Docker development execution:

```sh
uv run --locked python script/problem.py check examples/addition-chain \
  --runtime docker --output local/checks/addition-chain
```

Start a local Docker daemon first. `--output` must be a new directory outside the
problem source; otherwise the command generates a unique directory under
`local/checks/`. Failure returns nonzero and retains `report.json` and available
logs. A passing Docker check is **not** App Attest evidence or VM qualification.

## Author inputs

Existing `definition.json`, `content/`, `checks.json` and `reference/` remain the
source interface. `environment.json` adds optional preparation and explicit
execution requirements. See the complete
[addition-chain example](../examples/addition-chain/environment.json).

```json
{
  "version": 1,
  "requirements": {
    "os": "linux",
    "architecture": "arm64",
    "capabilities": ["offline-v1", "two-stage-data-v1", "initial-workspace-v1"],
    "minimum_free_disk_mib": 1024
  },
  "limits": {
    "harness": {"memory_mib": 512, "timeout_seconds": 60, "cpus": 1},
    "candidate": {"memory_mib": 512, "timeout_seconds": 60, "cpus": 1},
    "scorer": {"memory_mib": 512, "timeout_seconds": 60, "cpus": 1}
  },
  "artifact": {"format": "Document the data format here", "schema_version": "1", "max_bytes": 67108864},
  "score": {"name": "Score", "unit": "", "kind": "number", "direction": "minimize"},
  "verification_gaps": []
}
```

Omitted fields use these defaults. Unknown keys fail validation. Stage deadlines
can be 1–86,400 seconds; memory and CPUs must fit the actual Docker daemon.
These are authoring backend limits, not promises about another runtime.
`minimum_free_disk_mib` is a staging-space preflight, **not an enforced scratch
quota**. Problems needing a hard disk quota must request `scratch-quota-v1`,
which this backend rejects. Available space may change after preflight.

### Hosted runtime and research-track resources

`limits.harness`, `limits.candidate`, `limits.scorer` and `protected_stages`
bound offline `problem.py check` containers and trusted evaluator stages. To
declare the **live hosted solver workspace, concurrency policy and host VM tier**
consumed by Dungeness (`resources.agent`, `dev-scorer`) and the remote verifier
scheduler, add an optional `runtime` block to `environment.json`:

```json
{
  "runtime": {
    "workspace": {
      "cpus": 12,
      "memory_mib": 24576,
      "storage_mib": 20480
    },
    "evaluation": {
      "max_parallel_evaluations": 3,
      "max_parallel_model_requests": 16
    },
    "vm_tier": "memory-large"
  }
}
```

A `runtime` block is partial. Omitted fields keep the problem's current hosted
values; nothing is filled with fixed defaults:

| Field | Package problem (`environment.json`) | Release contract (`content/problem/releases/*.json`) |
| --- | --- | --- |
| `workspace.cpus`, `workspace.memory_mib` | `limits.harness` (`1` CPU / `512` MiB unless set) | `dungeness.resources.agent` `cpus` / `memory_mb` |
| `workspace.storage_mib` | `10240` | `dungeness.resources.agent.storage_mb`, else `10240` |
| `evaluation.max_parallel_evaluations` | `1` | `1` |
| `evaluation.max_parallel_model_requests` | The hosted service's current value | The hosted service's current value |
| `vm_tier` | `standard` | `standard` |

The validated runtime (`check_contract.environment()` for a package,
`check_contract.research_track()` for a track) keeps exactly the declared fields. A track's `runtime` merges over the bound problem's own
declaration field by field. The resolved values are only used to check the
declaration against its `vm_tier`:

| `vm_tier` | vCPUs | Host memory (MiB) | Instance types the verifier may select |
| --- | --- | --- | --- |
| `standard` | `4` | `8192` | `c7i.xlarge` |
| `large` | `8` | `32768` | `m7i.2xlarge`, `r7i.2xlarge` |
| `compute-large` | `32` | `65536` | `c7i.8xlarge` |
| `memory-large` | `32` | `262144` | `r7i.8xlarge` |

Each tier guarantees at least these values on every instance type the verifier
may select for it. An instance may be larger; a declaration may not rely on that.

Validation fails closed when the workspace alone exceeds the tier, or when the
workspace, the evaluation slots and `2048` MiB host/gateway overhead do not fit.
How slots are counted depends on the evaluator:

- **Package problems** start separate evaluator containers for each slot. One
  slot is `scorer + max(protected_stages)`, or `max(candidate, scorer)`.
  Memory is `workspace + slots × slot + 2048`. CPUs are `workspace + slots ×
  slot` with more than one slot, otherwise `max(workspace, slot)`.
- **Release contracts** run one shared Dungeness `dev-scorer` container
  (`resources.verifier`) that serves every slot. Each slot uses the sidecar's own
  per-slot budget (`2048` MiB for `ecdsa-fail/benchmark-sh`, its
  `SLOT_MEMORY_BYTES` default). Memory is `workspace + slots × budget + 2048`.
  CPUs are `workspace + verifier cpus` with more than one slot, otherwise
  `max(workspace, verifier cpus)`. The container must also hold `slots × budget
  + 512` MiB, the sidecar's own check. A runtime for a contract whose sidecar
  budget is unknown fails closed. For example, ECDSA v1 fits one slot on
  `standard` (`4096 + 2048 + 2048 = 8192` MiB) and needs `large` for two or
  three slots; four slots do not fit its `8192` MiB container.

Offline `problem.py check --runtime docker` continues to preflight local Docker
capacity against `limits` and `protected_stages` only, so authors can still test
reference harnesses on smaller developer machines.

Research tracks (`track.json`, `kind: "research-track"`, such as
[`problems/ecdsa-sprint/track.json`](../problems/ecdsa-sprint/track.json)) reuse
an immutable published problem under `run_limits` and may also declare an
optional `runtime` block for that track without republishing the problem.
`run_limits` use the verifier's bounds: `max_seconds` is an integer from `1` to
`21600`; `max_model_credits` is a finite number greater than `0` and at most
`200`.

Validate either a problem directory or a research-track directory with
`python3 script/problem.py validate <folder>`. For tracks, `validate` resolves
the bound problem in the repository, or uses an explicit `--problem-dir PATH`
for a package. Tracks declaring `runtime` fail closed if their bound problem
cannot be resolved. When the bound problem is a release contract, `validate`
also requires `problem.contract_sha256` to equal the SHA-256 of the canonical
JSON list holding that contract, the digest the verifier binds. A package's
served contract is built by the client, so this repository cannot recompute its
digest; the verifier rejects a mismatched `contract_sha256` when it loads the
track.

Capabilities:

| Capability | Guarantee |
| --- | --- |
| `offline-v1` | Harness, candidate builder and scorer containers have no network, model credentials or Docker socket. |
| `two-stage-data-v1` | Separate builder/scorer containers; only a bounded regular data file crosses the boundary after the builder has stopped. |
| `initial-workspace-v1` | The package's `workspace/` is copied into a fresh writable harness workspace for each run. |
| `isolated-candidate-subprocess-v1` | Declared evaluator stages run in separate containers, with bounded file transfers or JSON-line sessions. See [protected stages](protected-stages.md). |

Unknown capabilities fail before preparation. Scorers that execute candidate
programs while protecting an auditor or simulator must declare
`protected_stages` and use the supported isolation API. In the offline authoring
checker (`problem.py check`) and the released Mac VM, interactive evaluation
**from the participant harness**, hard scratch quotas, and this new stage API
remain unsupported. A protected-stage Docker check retains that
publication/qualification gap.

The initial problem workspace is optional and separate from the participant's
harness. Preparing evaluator dependencies does not automatically install solver
tools in arbitrary harness images. Authors can use the same prepared image for
their reference harness and document the tools available to harness authors.

Offline `problem.py check` supplies no feedback service or model access;
problems declaring `evaluator.research` receive an explicit unsupported result
instead of a partial pass that silently omits interactive evaluation.

`dungeness run-package` is the shared execution engine for `openrsi-problem-v1`
packages (used by local `openrsi-space` runs and aligned with hosted
`openrsi-space-verifier` package runs). Package runs remain **one-shot by
default** (`interactive_evaluation.enabled: false`, with `task.json` reporting
`"interactive": false`). Callers may **explicitly opt in**
(`interactive_evaluation.enabled: true`) to interactive `/evaluate` routed
through Dungeness's existing `gateway_evaluator.py` (`stateless-evaluator-v1`
host bridge) for packages without `evaluator.research` whose `score.py` safely
runs public dev grading without held-out final secrets (for example,
`consensus-fast-full` when `CONSENSUS_SEED_KEY` is absent). Both code-level
safety gates fail closed:
- Packages declaring `evaluator.research` fail closed when interactive
  evaluation is requested (no override or silent substitution of final
  `score.py`) until the pluggable `research` backend is supported.
- Interactive runs carrying held-out final grading secrets (`final_scorer_env`
  non-empty) fail closed so secrets never cross into interactive evaluation.
- All interactive containers are torn down before an independent final grading
  pass on the frozen candidate computes the authoritative result.

## Dependencies

Add this optional object to `environment.json`:

```json
{
  "dependencies": {
    "dockerfile": "Dependencies.Dockerfile",
    "downloads": [],
    "identities": {"toolchain": "exact-version", "library": "full-commit"}
  }
}
```

Each download has `path` (relative, unique), `url` (HTTPS, no credentials) and
`sha256` (64 lowercase hex characters). The manager is not involved.

1. The check snapshots source, verifies download hashes and copies inert bytes
   under `.openrsi-downloads/` in the temporary build context. It never unpacks a
   dependency archive or executes installation commands on the host.
2. Docker builds `Dependencies.Dockerfile`. All external `FROM` / `COPY --from`
   images must be digest-pinned; base-image retrieval uses Docker's digest
   verification. `RUN` steps have no network. `ADD`, external frontends and
   build mounts are rejected. Include every required download explicitly and
   install from local files.
3. Evaluator/reference builds receive `OPENRSI_DEPENDENCIES`, referencing the
   prepared image. Use `ARG OPENRSI_DEPENDENCIES` followed by
   `FROM ${OPENRSI_DEPENDENCIES}`. Both builds also run without network.
4. Downloads are cached by SHA-256 in `local/dependency-cache/` (or `--cache`).
   Docker reuses content-based build layers. Candidate execution never mounts
   these caches or gets access to the daemon. Its intermediate outputs stay in
   per-attempt directories.
5. The delivery retains the exported dependency image, its digest and declared
   identities. Identities are explanatory metadata; image/download hashes bind
   the actual bytes. No claim is made that arbitrary rebuilds are bit-reproducible.

For libraries distributed as many small cache objects, a download entry may be
`{"manifest":"cache-downloads.json.gz"}`. This source-controlled gzip file contains
a JSON array of ordinary `{path,url,sha256}` entries. Manifests cannot nest;
each expands to at most 8 MiB and the complete recipe to at most 20,000 downloads.
The source hash binds the manifest; every downloaded object is still SHA-256
verified before the offline build. Downloads use up to 16 concurrent requests.
Only inert bytes cross into the build context.

`requirements.architecture` may be `["arm64","amd64"]` for a portable recipe.
Docker checks then use the daemon's architecture by default. Set
`DOCKER_DEFAULT_PLATFORM=linux/amd64` or `linux/arm64` to test the other declared
target explicitly; reports distinguish native execution from emulation.
A download may add `"architectures":["amd64"]` to avoid fetching a toolchain
for the other target. Fixed-architecture declarations keep their existing
behavior. Publication still supports ARM64 only.

Private package registries that require credentials inside build steps are not
supported. Do not put credentials in source or dependency URLs.

## Candidate and result interfaces

The harness reads its task from `$OPENRSI_TASK` and writes under
`$OPENRSI_WORKSPACE`. Its candidate directory is selected by
`definition.json` → `evaluator.candidate_path`.

| Stage | Reads | Writes |
| --- | --- | --- |
| Harness | `/problem`, task, fresh initial workspace | `/workspace/repo/<candidate_path>` |
| Candidate preparation | `/candidate` (read-only) | `/work/submission` |
| Trusted scoring | `/input/submission` (read-only) | `/output/result.json` |

Candidate directories allow at most 2,000 regular files, 8 MiB per file and
64 MiB total. Links, devices, FIFOs and path traversal are rejected. The transferred
artifact is one regular file, not a directory, bounded by `artifact.max_bytes`
(at most 8 GiB). It may be an archive, but the problem must define its format,
allowed contents and safe bounded parsing. Never blindly extract or execute it
in the scorer. Other builder files do not cross the boundary.

Containers have read-only roots, dropped capabilities, no new privileges, no
healthchecks, a 128-process limit, core dumps disabled and a private 256 MiB
temporary filesystem. Harness/build processes use UID 10000; scoring uses UID
20001. Writable working directories are separate. The checker removes containers
before transferring artifacts or beginning another attempt.

`result.json` is UTF-8 JSON, at most 64 KiB:

```json
{"status":"evaluated","score":12345,"metrics":{"simulations":100}}
```

or:

```json
{"status":"invalid","reason":"invalid_proof"}
```

- `evaluated` requires a finite nonnegative score. `invalid` must not include a
  score. Optional `reason` is a string of at most 4,096 characters; `metrics` is
  an object.
- `score.kind: integer` rejects floating-point results. Integer precision is
  preserved; scores above `2^53-1` fail explicitly because current consumers
  cannot safely represent them. `score.direction` declares `minimize` (default)
  or `maximize`; retain that direction with the raw score when comparing results.
  Do not silently convert or round a challenge's score.
- The scorer exits zero for both scored and rejected candidates. Its nonzero
  exit, timeout, malformed result or missing result is an infrastructure failure.
- A missing/prohibited candidate, candidate build nonzero exit, timeout, memory
  exhaustion or oversized output is candidate rejection with a distinct reason.
  A zero build exit with no usable artifact is also rejection.
- Builder exit codes **125–127 are reserved for infrastructure failures**:
  use 125 for missing dependencies or adapter setup failures; 126/127 identify
  command launch failures. Normalize rejected candidate compilations to exit 1.
  Include toolchain verification in the dependency Dockerfile. The checker
  cannot infer a missing library from an arbitrary compiler's stderr.
- Failure of the reference harness is a failed check, even if a fixture passes.
  Infrastructure failures cannot satisfy an expected-invalid fixture.

The adapter owns scenario profiles, seeds and aggregation rules. Pin them in
source; the checker does not invent benchmark-specific semantics.

## Testing and immutable delivery

The command builds and exports the package **before** testing. It reloads the
exported evaluator image and consumes statement/workspace files extracted with
the existing bounded package reader. It runs valid/invalid fixtures, a built-in
missing-candidate case and the complete reference harness twice. Each reference
attempt starts from a fresh initial workspace. Compatibility, repeatability and
verification gaps are separate report fields. Two matching repetitions are
evidence, not a proof of determinism or evaluator soundness.

The delivery directory contains:

- `package.tar`: unchanged `openrsi-problem-v1` payload.
- `manifest.json`: unsigned execution manifest, binding the payload hash/size
  and evaluator image identity.
- `reference.tar.gz`, optional `dependencies.tar.gz`: immutable exported images
  for reviewers, not added to the published problem package.
- `report.json`: source and tool hashes, runtime/engine/platform identity,
  limits, image identities, file hashes, test results and verification gaps.
- `logs/`: bounded output tails from build and execution stages.

Only a passing check without declared verification gaps is marked ready for
the publication workflow. This does not mean approved for attested execution.
Source changes during a check fail it; source, tool or delivery changes afterward
invalidate review/publication validation. Output directories are never reused.
Persist the actual directory in the PR's authorized artifact storage and link it;
a hash alone does not let reviewers retrieve the bytes. The command performs
no uploads, and GitHub remains the source review interface.

Generate the review handoff with:

```sh
uv run --locked python script/problem.py review problems/my-problem \
  --report /PATH/TO/DELIVERY/report.json
```

This validates freshness and includes the package hash, tested runtime, gaps,
artifact-link placeholder and replay command.

With the same source and tools, reviewers can retest those bytes without builds:

```sh
uv run --locked python script/problem.py check problems/my-problem \
  --runtime docker --prepared /PATH/TO/DELIVERY --output local/checks/review
```

The runtime is rediscovered on every check. One report establishes only the
specific artifact/backend combination it records, not other architectures.
Docker's daemon architecture and target architecture determine the reported
native/emulated mode. Emulation availability is confirmed by actual execution,
not assumed from the host CPU.

## Authorized publication

After reviewing source, retrieving the delivery and reproducing checks, an
operator can publish the same package without Docker or a rebuild:

```sh
uv run --locked python script/publish-problem.py release-prepared \
  --problem problems/my-problem --delivery /PATH/TO/DELIVERY \
  --key /PRIVATE/signing.key --store /PUBLIC
```

This validates current source/tools, all delivery hashes, successful checks and
absence of declared verification gaps. It signs the canonical manifest, copies
and revalidates the exact payload, and updates the catalog under the existing
publisher lock. It first records the release in the store's
[`history.json`](publishing.md#publish), so the same id and release can never
be published with other bytes, even after retirement. Signatures and catalog
metadata stay outside the immutable payload. A changed package must be tested again.

Reports are author-controlled evidence, not cryptographic execution attestations.
Publisher review is still required, as is separate approval of the app/runtime
and problem for attested runs. The checker cannot establish proof-to-executable
correspondence or resolve other evaluator trust concerns through smoke tests.
