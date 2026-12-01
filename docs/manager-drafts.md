# Local problem projects

A project is a persistent local draft, separate from a signed catalog release.
It can contain only an idea, incomplete source, a blocked check, or tested source. Registration never executes, signs, publishes or uploads source.

Start the manager from its checkout with this authoring checkout configured:

```sh
uv run --extra mac python tools/local-dashboard/server.py --mac-only --port 8000 --no-runtime-setup --background \
  --problem-tools /absolute/path/to/openrsi-problems
```

The equivalent setting is `OPENRSI_PROBLEM_TOOLS`. This path must contain
`script/problem.py` and `script/problem_check.py`.

## Agent handoff without a browser

Save a brief in **Create problem → Import a problem** and copy its agent instructions.
Those instructions contain a persistent project ID. Work from the problem
source checkout in your coding app or terminal, preserving other work.

From the authoring-tools checkout, register the source early, even if incomplete:

```sh
uv run --locked python script/problem.py register /absolute/path/to/problem \
  --manager http://127.0.0.1:8000 --project-id PROJECT_ID
uv run --locked python script/problem.py check /absolute/path/to/problem \
  --runtime docker --local-only --manager http://127.0.0.1:8000 --project-id PROJECT_ID
```

Omit `--project-id` to create a project for an existing folder. Repeated
registration returns the same project. Keep its ID and folder while iterating;
do not store manager metadata in the package source.

Check registers the latest revision and delivery path before execution. The
manager reads progress/results from that evidence. Unsupported capabilities and
incomplete evaluators remain visible as blockers. `--runtime selected` checks the
selected Mac runtime and explicitly fails if unsigned drafts are unsupported.

No browser-control permission is needed. The CLI reads the manager's loopback
entry page and keeps its access token in memory. Alternatively, supply
`--token-file /absolute/state/api-token` or `OPENRSI_MANAGER_TOKEN_FILE`. Never
print, commit or paste the token.

If the manager was unavailable, the check still saves local evidence. Reattach it:

```sh
uv run --locked python script/problem.py attach-check /absolute/path/to/problem \
  --delivery /absolute/path/to/check-output --manager http://127.0.0.1:8000 \
  --project-id PROJECT_ID
```

Use `--no-register` for standalone checks. The manager uses this option for its
own jobs. An external check without a final report shows **Waiting for check
report**, not a fabricated success.

## When an agent cannot connect to localhost

Use file transport. These commands never contact the manager:

```sh
uv run --locked python script/problem.py register /absolute/path/to/problem \
  --handoff local/problem-handoff.json --project-id PROJECT_ID
uv run --locked python script/problem.py check /absolute/path/to/problem \
  --runtime docker --local-only --handoff local/problem-handoff.json --project-id PROJECT_ID
```

Omit `--project-id` if no manager brief exists. Keep the handoff outside the
problem source. Return the file path and access blocker. Once an agent session
has localhost access, use the CLI's authenticated Manager client to send the
JSON to `POST /api/problem-project-import`. Import only attaches metadata and
reports; it does not execute, publish or upload source. Re-importing reuses the
same project and check records.

A handoff references local source/report paths, so retain them. The manager can
follow a registered delivery while its report is being written. Import an updated
handoff to attach additional delivery directories. This solves the transport
restriction without expanding the agent's browser or network permissions.

## Local harness experiments

**Create problem → Try a harness** works immediately after source registration.
It builds and executes local Docker images; no prior test pass, image export,
publishable archive or Mac app is required. The reference harness makes no model
calls. For other harnesses, the dashboard's **Model calls** section offers existing
Codex or saved OpenAI/Anthropic credential profiles. The separate Dungeness
gateway owns access credentials and accounting; the harness cannot read the
credential file or reach the Internet directly. The CLI defaults to model-free execution:

```sh
uv run --locked python script/problem.py run-draft /absolute/path/to/problem \
  --harness /absolute/path/to/offline-harness \
  --output /absolute/path/to/new-run-output
```

Omit `--harness` to use the reference harness. `--prepared PATH` is optional and
explicitly selects the older publication-package path. Source runs capture and
validate the source before execution. The manager binds each run to its
registered source hash and refuses unregistered edits. Results retain source
and harness hashes, image identities, candidate output and bounded logs.
Build, run and evaluation phases are visible during execution. An invalid
candidate is a completed evaluation; infrastructure failure remains an error.

Source changes mark prior checks outdated. Old reports remain available.
Publication-only gaps do not block a passing offline test, but remain visible and
may prevent publication. A local test is not proof or an eligible submission.

## Moving a source folder

For an intentional repository move (for example, beta promotion), stop active
checks/runs, move the folder, then retain its project ID:

```sh
uv run --locked python script/problem.py register /new/source/path \
  --project-id PROJECT_ID --relocate-from /previous/source/path
```

The manager requires the exact previous registered path to be absent and the new
path to be unclaimed. It retains revisions, reports, runs and relocation history.
Retries are idempotent. Ordinary registration still rejects accidental path changes.
This requires a manager supporting `relocate_from`; an older manager rejects the
request without changing the project. Add `--handoff /path/outside-source/move.json`
to retain the update for import after upgrading the manager.

## HTTP contract and storage

All endpoints use the existing loopback Host/origin checks and Bearer token.
Requests are JSON, at most 64 KiB.

| Endpoint | Request / purpose |
| --- | --- |
| `GET /api/problem-projects` | Projects, revisions, checks, local runs and configured tools |
| `POST /api/problem-projects` | `{brief, request_id}` creates; `{path}` registers; `{project_id, path}` attaches; `{project_id, brief}` edits; `{project_id, archived}` archives/restores |
| `POST /api/problem-project-import` | Import a version-1 `openrsi-problem-handoff` document; never executes work |
| `POST /api/problem-project-check` | `{project_id, request_id, runtime:"docker"}` starts local source checks (no packaging) |
| `POST /api/problem-project-checks` | `{project_id, check_id, directory}` attaches an external delivery |
| `POST /api/problem-project-run` | `{project_id, request_id, harness_path?, access?, model?, max_cost_microusd?, max_elapsed_ms?}` starts a local experiment |
| `GET /api/problem-project-log?project_id=…&record_id=…` | Bounded check/run logs and report |

Project IDs come from the manager. Request/check IDs are stable UUIDs retained
across retries; retries cannot silently start duplicate jobs. Paths refer to
absolute folders on this Mac.

Projects live in `dashboard-state/problem-projects/index.json`; managed jobs and
evidence live under their project IDs. External deliveries stay at the supplied
paths, so retain those directories. Archiving preserves source and evidence.
Browser-only briefs migrate idempotently using their old IDs; failed migration
keeps the browser copy.
