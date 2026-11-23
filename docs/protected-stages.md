# Protected evaluator stages v1

The **local Docker authoring backend** implements
`isolated-candidate-subprocess-v1`. The trusted scorer can run declared commands
in separate containers and exchange JSON messages with a candidate process.
Neither the scorer nor a candidate receives a Docker socket. Package commands
never execute on the Mac host.

This is an authoring/development capability. The released Mac VM does not yet
implement it. Checks retain that qualification gap and cannot use a passing
Docker report to publish a compatible signed Mac release.

See [the runnable example](../examples/protected-stages) and run:

```sh
uv run --locked python script/problem.py check examples/protected-stages \
  --runtime docker --handoff local/stages-handoff.json
```

## Declare commands and limits

Add `isolated-candidate-subprocess-v1` to `requirements.capabilities` and
`protected_stages` to `environment.json`:

```json
{
  "protected_stages": {
    "proof": {
      "command": ["python", "/opt/problem/stages/proof.py"],
      "limits": {
        "memory_mib": 4096, "cpus": 2, "timeout_seconds": 1800,
        "pids": 256, "tmp_mib": 1024
      },
      "transfer_max_bytes": 268435456,
      "transfer_max_files": 10000
    },
    "protocol": {
      "command": ["/opt/problem/stages/protocol-worker"],
      "limits": {"memory_mib": 1024, "cpus": 1, "timeout_seconds": 600},
      "protocol": {
        "max_message_bytes": 2097152,
        "max_exchanges": 100000,
        "max_output_bytes": 536870912
      }
    }
  }
}
```

Commands are fixed argument arrays from the checked source; requests cannot
supply commands, extra mounts, environment variables, credentials or images.
Every stage uses the tested evaluator image. Install its tools and stage wrappers
there. The same API works for compilers, proof checkers, search programs and other
problem types; the platform contains no Lean or consensus rules.

There may be at most 32 declared stages, 256 stage invocations per evaluation,
and **one active stage at a time**. The scorer stays alive while that stage runs.
Preflight checks each stage's memory/CPU request **plus the scorer's allocation**
against the local Docker daemon. The overall scorer deadline includes all stages.
Per-stage deadlines do not extend that deadline.

Limits: memory 64 MiB–1 TiB, CPU 1–1024, time 1–86400 seconds, PIDs 16–4096
(default 128), tmpfs 1–16384 MiB (default 256). Actual host capacity limits apply.
Requests are ceilings, not measured requirements.

## Boundaries and data transfer

| Component | Readable inputs | Writable state |
| --- | --- | --- |
| Trusted scorer | Original `/input/submission`, evaluator image, exported stage artifacts | `/output`, own tmpfs, broker request mailbox |
| Each protected stage | Fresh `/input` snapshot of explicitly selected files, read-only evaluator image | Fresh `/work`, private bounded tmpfs |

Stages use separate containers, PID/mount namespaces, no network, no added
capabilities, no privilege escalation, non-root UID 10000, read-only image roots,
CPU/memory/PID limits and an enforced deadline. They cannot access the scorer's
`/output`, its mailbox, other sessions' working directories, or the Docker socket.
Image contents are readable by stages; do not bake scorer-only secrets into that
shared image.

Only named inputs cross into a stage. Input values must be absolute scorer paths
below `/input`, `/output`, or `/run/openrsi-stage-artifacts`. Input names are single
file/directory names mounted below the stage's `/input`.

After a stage stops, the broker removes the entire container and exports its
`/work` as a fresh read-only artifact directory. It traverses transfers using
directory file descriptors and rejects symlinks, FIFOs, devices, traversal and
unsupported file types. Files become read-only and non-executable; wrappers can
copy a compiled executable into `/work` and set its mode when needed.

Transfers default to 64 MiB and 2000 entries; each stage can request up to 8 GiB
and 50000 entries. These are **transfer limits**, not live disk quotas. A hard
scratch quota is still unsupported. Artifact directories never overlay auditor,
framework, dependency or authoritative result paths.

Treat all exported candidate bytes and protocol messages as untrusted data.
Isolation does not make a candidate's claimed proof, verification receipt,
simulation trace or score authoritative.

## Scorer API

The scorer receives `/run/openrsi-sdk/openrsi_stages.py` read-only and
`PYTHONPATH=/run/openrsi-sdk`. Use one `Stages` instance sequentially:

```python
from openrsi_stages import Stages, StageFailed

stages = Stages()
built = stages.run("proof", {"source.json": "/input/submission"})
if built["status"] != "exited" or built["exit_code"] != 0:
    # The problem decides whether this is an invalid candidate.
    ...

proof_files = built["outputs"]  # /run/openrsi-stage-artifacts/<session>
# Run an independently protected audit stage using only the intended files.
# Never overwrite its auditor/framework with candidate-generated build outputs.

with stages.start("protocol", {"program": proof_files + "/program"}) as worker:
    response = worker.exchange({"operation": "step", "visible_state": {...}})
    # Validate response against the trusted simulator's state and rules.
    # Keep hidden simulator state and score aggregation in this scorer.
    completion = worker.finish()
    # Require the expected status/exit code.
```

`run(name, inputs)` runs to completion. `start` returns an interactive session;
`exchange(value)` sends one JSON line and reads one JSON line. `finish()` closes
stdin, waits for exit, and exports outputs; `close()` stops the process without
exporting outputs. Exiting the context closes any remaining session.

Protocol defaults are 64 KiB per request/response line, 10000 exchanges and 64 MiB
total stdout/stderr per session. Each declared stage can override them in its
`protocol` object: `max_message_bytes` (1024–8388608 bytes, including the newline),
`max_exchanges` (1–1000000), and `max_output_bytes` (1024–1073741824 bytes).
These declarations are recorded in check reports and stage evidence. They are
ceilings, not evidence that a workload fits; run the actual workload to qualify it.

For example, a 1 MiB binary callback payload encoded as base64 fits a 2 MiB
message allowance when its other fields fit too. The platform carries the complete
message; the adapter does not need to implement chunking. Keep protocol stdout
exclusively for JSON responses. Retained logs are bounded tails. A stage that never
replies hits its declared wall-clock deadline. Binary/native programs can use a
small wrapper implementing this JSON-line protocol.

Results:

- Normal completion: `{"status":"exited","exit_code":0,"outputs":"…","stdout":"…"}`.
- Candidate limits/protocol/transfer failures: status such as `timeout`,
  `memory_limit`, `output_limit`, `protocol_invalid_json` or `transfer_file_policy`.
  `run`/`finish` return that result; `exchange` raises `StageFailed` with `.result`.
- Missing declared executable/toolchain, Docker failure, invalid broker requests
  or broker failure raise `InfrastructureError`. These also fail the outer
  check even if the adapter catches the exception. Do not label infrastructure
  failures as candidate rejection.

Only the trusted scorer writes `/output/result.json` using the existing result
schema. It must check stage outcomes and validate candidate responses itself.

## Non-Python adapters

The transport is a sequential local file protocol. Only the scorer mounts the
mailbox specified by `OPENRSI_STAGES`. Atomically rename a complete UTF-8 JSON
file to `request.json` and wait for `response.json` with the matching sequence.
Sequences start at 1 and increase by one; only one request may be outstanding.

```json
{"version":1,"sequence":1,"operation":"start","stage":"protocol","inputs":{}}
```

Operations and additional fields:
`run`/`start`: `stage, inputs`;
`exchange`: `session, value`;
`finish`/`stop`: `session`.
Responses contain `sequence` and either `result` or `error`. Request and response
envelopes are bounded at 16 MiB and use compact UTF-8 JSON. The smaller declared
stage message limit also applies to callback data. Do not start another client
with a reset sequence inside the same scorer. The Python SDK is the reference implementation.

## Consensus Fast adapter guidance

Use distinct stage wrappers for proof build, audit, extraction and compilation.
Pass explicit bounded outputs forward; no shared writable build/cache directory.
Keep independently prepared auditor/framework files in the immutable image.

For simulation, run candidate callbacks in an interactive stage and adapt the
trusted simulator to exchange messages with them. **Do not load a candidate
native library into the scorer process.** The adapter must validate callback
responses and keep authoritative scenario state and aggregation on the trusted
side. This API supplies the process boundary; it does not automatically adapt
the upstream ABI or establish proof-to-executable correspondence.

The problem agent still needs to finish the pinned dependency recipe, these
wrappers, and full baseline/invalid/repeat tests. Preserve upstream trust and
redistribution gaps. No Consensus Fast score is established by the platform's
small example passing.

## Evidence and cleanup

Reports bind the source/tool hashes, evaluator image, declared stage limits and
per-evaluation stage logs. Logs record stage/session identities, input/output
inventory hashes, exit status and exchange counts. Generated artifact contents
remain untrusted. Containers stop before exports; scorer termination cancels the
active stage. Check reports retain stage-log hashes and reject changed evidence.
This is local authoring evidence, not hardware attestation.
