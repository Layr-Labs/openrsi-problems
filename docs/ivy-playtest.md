# Ivy playtest and Dungeness integration

Researchers and workspace participants can author, validate, and evaluate
`openrsi-problem-v1` problems and `openrsi-exec-v1` agent harnesses directly on
Cloud Ivy (`Layr-Labs/agent-compose`) before opening a pull request here. Runs
execute inside disposable E2B Linux VMs using `script/problem.py check` and
`dungeness run-package`, fund model calls through each participant's connected
subscription without platform OpenRouter re-execution, persist records to Ivy
Drive, and project Yukon-compatible `/public/problems` and `/public/runs` feeds
from a single shared `*.ivyup.io` service.

This document specifies how the package contract, Dungeness container plane,
Ivy subscription credential broker, Ivy Drive branch/ACL model, and Yukon feed
schemas compose without upstream changes to `agent-compose` or `dungeness`.

## Execution model: ephemeral workflow + shared feed

Playtesting uses two project-scoped resources in Ivy:

1. **`openrsi-playtest` step workflow (ephemeral batch compute):** Registered
   into an Ivy project (`agentc register --project <project-id>`) on an E2B
   `8vcpu-8gb` Linux VM with `dockerd`. No long-running verifier server is
   deployed per challenge or per submission: each invocation boots a fresh VM,
   builds and runs the containers, merges outputs onto Ivy Drive, and tears the
   VM down immediately.
2. **`openrsi-draft-feed` Project Cloud service (shared scale-to-zero dashboard + feed):**
   One lightweight `shared-1x-512` Fly.io machine per project (`dev` environment,
   sleeping at zero compute when idle, `[deploy] strategy = "immediate"` for
   in-place updates without allocating a second machine) connected to the
   project's `cloud/` Drive folder (`agentc cloud connect openrsi-draft-feed --to drive`).
   It reads all published catalog entries, un-registered draft folders, and run
   records directly off Drive on request, serving both a workspace-gated
   multi-challenge Playtest Dashboard (`/`, `/?problem=<id>`, `/widget`) and
   Yukon-compatible `/public/problems` and `/public/runs` JSON endpoints.

```mermaid
flowchart TB
    subgraph Roles["Ivy Project Members"]
        Res["Researcher\n(authors openrsi-problem-v1 on Drive)"]
        Sol["Solver / Playtester\n(submits openrsi-exec-v1 agent harness)"]
    end

    subgraph E2B["Disposable E2B VM (8vcpu-8gb + dockerd) — openrsi-playtest"]
        Step1["1. check_package\nproblem.py check --runtime docker --local-only"]
        subgraph Step2["2. run_dungeness_package (mode = 'run')"]
            H["openrsi-harness container\n(starts from fixed content/workspace/)"]
            GW["dungeness-gateway container\n(+ E2B host CA in certifi, pricing.yaml)"]
            EV["openrsi-eval-<id> container\n(swapped per problem: build.py + score.py)"]
            H -->|"OPENAI_BASE_URL / ANTHROPIC_BASE_URL"| GW
            H -.->|"/run/openrsi/evaluate"| GW
            GW -.->|"stateless-evaluator-v1"| EV
        end
        Step3["3. publish_draft_feed\nfsync result.json, events.jsonl, feed-item.json"]
        Step1 --> Step2 --> Step3
    end

    Edge["Ivy / E2B Egress Proxy\n(swaps placeholder Bearer -> real OAuth token)"]
    Vendor["Model Vendor API\n(chatgpt.com / api.anthropic.com)"]
    Drive["Ivy Drive (main branch)\nprojects/<slug>/cloud/openrsi-playtest/"]
    Feed["openrsi-draft-feed (*.ivyup.io)\nDashboard (/?problem=...) · Home Widget (/widget)\nGET /public/problems · GET /public/runs"]
    Yukon["Yukon Dev (/openrsi)\n(optional / future ?draft=...)"]

    Res -->|"mode = 'setup'"| Step1
    Sol -->|"mode = 'run' (--funding subscription)"| Step1
    GW -->|"HTTPS + account_id + placeholder token"| Edge
    Edge -->|"real OAuth token"| Vendor
    Step1 -->|"catalog/problems/<id>@<release>.json"| Drive
    Step3 -->|"runs/<evaluation_id>/*"| Drive
    Drive -->|"DRIVE_URL + DRIVE_TOKEN"| Feed
    Feed -->|"Yukon catalog & runs schemas"| Yukon
```

## Problem-agnostic two-role workflow

Nothing in `openrsi-playtest` is hardcoded to a specific benchmark. Every
execution dynamically reads `definition.json`, `environment.json`,
`checks.json`, and `content/` from the selected challenge folder on Ivy Drive.

### 1. Researcher role: authoring and `mode: "setup"`

Researchers develop `openrsi-problem-v1` packages directly on Ivy Drive inside
an Ivy Cloud Session (or upload them via the Files UI) without pushing to
GitHub:

- Copy an existing starter package on Drive (such as `echo.42` or
  `addition-chain`) to a new folder, edit `definition.json`,
  `environment.json`, `Dockerfile`, `build.py`, `score.py`, `content/`,
  `tests/`, `checks.json`, and `reference/`, and land the session branch onto
  Drive `main` via `agentc merge`.
- Invoke `openrsi-playtest` with `{"mode": "setup", "draftName": "<id>"}` (or a
  custom `draftDrivePath`).

In `setup` mode, Step 1 (`check_package`) runs:

```sh
python3 script/problem.py check <pkg_dir> \
  --runtime docker \
  --local-only \
  --no-register \
  --output <check_out>
```

If any schema check, positive/negative/invalid fixture in `checks.json`, or the
`reference/` harness fails in Docker, the workflow fails before writing any
catalog entry. When `problem.py check` passes, the step builds the problem's
evaluator image, records `source_sha256`, `tools_sha256`, `evaluator_image`,
and canonical `contract_sha256`, mirrors custom `draftDrivePath` packages into
`cloud/openrsi-playtest/drafts/<id>/`, and writes
`cloud/openrsi-playtest/catalog/problems/<id>@<release>.json`. Steps 2 and 3
skip solver execution (`evaluationStatus: "package_checked"`, zero model spend).

### 2. Solver and playtester role: agent harnesses in `mode: "run"`

Participants submit **agent harnesses** (`openrsi-exec-v1`: `harness.json` +
`Dockerfile` + agent entrypoint), never pre-computed static answers. Static
candidate fixtures belong strictly in `checks.json` / `tests/` during
`mode: "setup"`; accepting raw static outputs in `mode: "run"` would bypass
metered execution and allow offline computation to appear at `$0` model spend.

When invoked in `mode: "run"` with `draftName`, `solverUsername`, and
`harnessName` (or `harnessDrivePath`) under `--funding subscription`:

1. **Package lock (`check_package`):** Validates the target problem package,
   builds its `openrsi-eval-<id>` Docker image, and reuses the published
   `contract_sha256` from `catalog/problems/<id>@<release>.json` whenever
   `source_sha256` is unchanged (preventing fresh Docker image build timestamps
   from drifting the contract digest or marking earlier runs `historical` across
   concurrent solver invocations).
2. **Isolated container execution (`run_dungeness_package`):** Builds the
   solver's `openrsi-harness` image and `dungeness-gateway`, constructs a
   `schema_version: 1` `dungeness.package.runner` spec, validates it with
   `--validate-only`, and runs `dungeness.package.runner.main([spec_path])`:
   - The harness container starts from the problem's fixed initial workspace
     (`content/workspace/` and `content/problem/`).
   - The harness container has no direct internet egress and no access to
     `score.py` or the evaluator container's filesystem; it communicates only
     with `dungeness-gateway` for LLM calls and optional interactive
     `/run/openrsi/evaluate` (`stateless-evaluator-v1`, `mode: "score"`) calls.
   - After the harness exits (or hits `maxSeconds` / `maxModelCredits`),
     Dungeness tears it down and launches a clean final grading container from
     the problem's evaluator image (`build.py` followed by `score.py`) to write
     authoritative `result.json`.
3. **Ledger and cost-curve projection (`publish_draft_feed`):** Reads
   `result.json`, `record.json`, `harness.json`, `usage/summary.json`, and
   `usage/events.jsonl`, pairs each `evaluation.completed` event with cumulative
   `model.accounting` spend (`package-interactive-evaluator`) followed by the
   independent final grade (`terminal-verifier`), and writes the raw artifacts
   plus Yukon-formatted `feed-item.json` to `runs/<evaluation_id>/`.

## Subscription credential brokerage + Dungeness gateway

Both Ivy and Dungeness mediate model credentials, at different boundaries:

- **Ivy's outer VM credential broker:** When a user connects a ChatGPT/Codex or
  Claude subscription on Ivy and invokes a workflow with
  `--funding subscription`, Ivy refreshes OAuth tokens server-side in GCP Secret
  Manager and **never places the real OAuth token inside the E2B VM**. Instead,
  Ivy writes a sanitized credential inside the VM—for ChatGPT/Codex,
  `$HOME/.codex/auth.json` (`0600`) holding the non-secret `account_id` plus
  placeholder token strings; for Claude, a placeholder
  `CLAUDE_CODE_OAUTH_TOKEN`—and configures E2B's outer TLS-intercepting egress
  firewall to overwrite `Authorization: Bearer <placeholder>` with the real
  OAuth bearer token on outbound requests to the vendor host (`chatgpt.com` or
  `api.anthropic.com`).
- **Dungeness's inner Docker gateway (`dungeness-gateway`):** Runs inside Docker
  on the E2B VM to enforce `allowed_models`, `max_model_credits`, and
  `pricing.yaml` token accounting (`normalized_usd`). Because `dungeness-gateway`
  uses Python `httpx` with `certifi.where()`, it ignores the E2B host VM's
  system CA store (`/etc/ssl/certs/ca-certificates.crt`) by default and would
  otherwise reject E2B's TLS-intercepting egress proxy.

### Composing the two layers without upstream patches

Inside `run_dungeness_package`, the workflow bridges both mechanisms in four
lines of Docker configuration:

1. Builds `dungeness-gateway:base` from `dungeness/services/gateway`.
2. Layers the E2B VM's `/etc/ssl/certs/ca-certificates.crt` onto `certifi`'s CA
   bundle inside the gateway image:

   ```dockerfile
   FROM dungeness-gateway:base
   USER root
   COPY e2b-host-ca.crt /tmp/e2b-host-ca.crt
   RUN cat /tmp/e2b-host-ca.crt >> "$(python -c 'import certifi; print(certifi.where())')" \
       && rm -f /tmp/e2b-host-ca.crt
   USER gateway
   ```

3. Stages the VM's sanitized `$HOME/.codex/auth.json` (`0600`) into
   `model_access.codex_auth_file` for `provider: "openai-chatgpt"` (or stages
   the placeholder `CLAUDE_CODE_OAUTH_TOKEN` into
   `model_access.credentials_file` for `provider: "claude-subscription"`).

### Hop-by-hop anatomy of a live LLM call

1. **Harness container → `dungeness-gateway` (isolated Docker network):**
   The agent sends `POST $OPENAI_BASE_URL/responses`
   (`http://gateway:8080/model/chatgpt/v1/responses`, `store: false`,
   `stream: true`) with Dungeness's local per-run `OPENAI_API_KEY`.
2. **`dungeness-gateway` → E2B VM egress:**
   `dungeness-gateway` checks model policy and remaining `max_model_credits`,
   attaches `ChatGPT-Account-Id: <account_id>` and
   `Authorization: Bearer <placeholder>` from `codex_auth_file`, and opens an
   HTTPS request to `https://chatgpt.com/backend-api/codex/responses` (verifying
   TLS against the layered E2B CA).
3. **Ivy / E2B egress proxy (outside the VM) → vendor API:**
   The outer egress proxy terminates TLS, swaps `Bearer <placeholder>` for the
   invoking user's real OAuth access token, and forwards the request to OpenAI.
4. **Streaming response and accounting:**
   As SSE chunks return, `dungeness-gateway` extracts input, output, cached, and
   reasoning token counts, computes `normalized_usd` against `pricing.yaml`
   (even though actual API spend is `$0` on a personal subscription), appends a
   `model.accounting` event to `usage/events.jsonl`, and streams the response to
   the harness container.

Neither the untrusted solver container nor `dungeness-gateway` ever holds a
usable OAuth secret, while every run produces standardized `normalized_usd`
cost curves comparable across participants.

## Ivy Drive paths, branch merges, and access boundaries

### Path mapping across Ivy surfaces

Ivy mounts one versioned Drive (`factory_disks`, backed by `fs-gateway`) per
workspace factory (`default`). The same folder appears under three prefixes
depending on the caller:

| Surface | Root prefix | Example path for project slug `test-challenges` |
| --- | --- | --- |
| E2B workflow / session sandbox (FUSE) | `/factory/files/` | `/factory/files/projects/test-challenges/cloud/openrsi-playtest/` |
| Ivy Files UI & `agentc files` CLI | *(omits `files/`)* | `projects/test-challenges/cloud/openrsi-playtest/` |
| Project Cloud `DRIVE_URL` (`--to drive`) | `<project-home>/cloud/` | `openrsi-playtest/catalog/problems/echo.42@v3.json` |

### Why artifacts live under `<project-home>/cloud/`

Connecting a Project Cloud service via `agentc cloud connect <service> --to drive`
mints a rotating `DRIVE_TOKEN` scoped strictly to `<project-home>/cloud/`: the
service can read `<project-home>/cloud/**` and write only
`<project-home>/cloud/<service>/**`. It can never read chat folders, private
notes, or sibling folders under `projects/<slug>/` outside `cloud/`. Storing
`openrsi-playtest/{catalog,runs,drafts,harnesses}` under `<project-home>/cloud/`
exposes the catalog and run records to `openrsi-draft-feed` without granting the
web server access to the rest of the project's Drive.

### Per-run Drive branches, FUSE durability, and auto-merge

- **Branch isolation and merge:** Workspaces commonly enforce
  `agentsWriteMain = false`, which blocks direct API-key writes to Drive `main`
  (`403 main_write_policy`). Workflow runs instead fork a copy-on-write branch
  (`run-<run_id>`) mounted at `/factory/files`, write all outputs onto that
  branch during execution, and atomically auto-merge into `main` when the run
  completes (`mergePolicy: "auto"`).
- **FUSE write safety:** Running as `root` inside E2B on a FUSE mount requires
  extracting archives with `tar --no-same-owner --no-same-permissions` (avoiding
  `chown` `EPERM` and delayed-`chmod` `0000` files), copying trees via explicit
  `read`/`write` + `fsync` rather than `copy_file_range`, and running `sync`
  before step exit so `feed-item.json` is flushed to `fs-gateway` prior to
  branch teardown.

### Read/write visibility and hidden test data

- **Across workspaces:** Strictly isolated by tenant RLS and signed `fs-gateway`
  tokens.
- **Within the workspace:** If the Ivy project is *Private*, non-members receive
  `404` on `projects/<slug>/**` and on the project-scoped `openrsi-playtest`
  template. Within the project, *Viewer* seats have read-only access and
  *Developer / Admin* seats can invoke workflows and merge branch writes.
- **Evaluator visibility:** Although Dungeness isolates the solver container
  from `score.py` at runtime, project members can browse
  `projects/<slug>/cloud/openrsi-playtest/drafts/` in the Files tab. This
  matches `openrsi-problems` for public-evaluator challenges (`echo.42`,
  `ecdsa.fail`, `addition-chain`). If a draft challenge relies on secret
  held-out test inputs that workspace solvers must not inspect, keep authoring
  in a separate researcher-only private project or encrypt held-out fixtures
  with a write-only Ivy project/workflow secret rather than committing plaintext
  fixtures to the shared project folder.

## Playtest dashboard, Home widget, and Yukon feed (`*.ivyup.io`)

Rather than deploying a separate Project Cloud machine per challenge (which
quickly exhausts Fly.io org machine quotas), a single shared `openrsi-draft-feed`
service (`access: "workspace"`, `[deploy] strategy = "immediate"` in `fly.toml`)
serves every OpenRSI challenge in the project behind Ivy's workspace SSO edge:

- **Multi-challenge Playtest Dashboard (`GET /`, `GET /?problem=<id>`, `GET /challenges/<id>`):**
  Auto-discovers every validated challenge in `openrsi-playtest/catalog/problems/*.json`
  and any un-registered draft in `openrsi-playtest/drafts/*/definition.json`,
  enriched with `content/problem/description.md`, `environment.json`, and starter
  workspace filenames. Renders a challenge switcher, interactive **Score vs.
  Normalized Cost (`$`)** and **Score vs. Wall Time (`s`)** curves, an
  auto-refreshing (15s) leaderboard with expandable `/evaluate` checkpoint trails,
  and a **"Submit an Agent Harness"** prompt/CLI builder (built-in subscription
  harnesses, inline Python `agent.py`, or custom Ivy Drive harness folders).
  No solver code executes on this web server; copied prompts/commands dispatch
  isolated `openrsi-playtest` E2B VMs.
- **Ivy Home widget (`GET /widget`, `GET /.well-known/ivy-widgets.json`):**
  Exposes an embeddable `OpenRSI Challenges` tile (`sizes: ["M", "L", "XL"]`)
  implementing Ivy's `ivy:hello` / `ivy:init` / `ivy:ready` / `ivy:open`
  postMessage contract, with `/go/problem/<id>` redirects so clicking a tile row
  opens the full challenge board.
- **Dashboard API (`GET /api/dashboard`):**
  8-second coalesced in-memory cache combining catalog entries, draft specs, and
  run metrics (with a 2.5-second SSR hydration bound so cold wakes never time out
  Home widget frames).
- **Yukon-compatible JSON feeds (`GET /public/problems`, `GET /public/runs`):**
  - `GET /public/problems` reads sorted `openrsi-playtest/catalog/problems/*.json`
    entries and emits `{ problems, funded_packages, sources }` (`problemCatalogSchema`).
  - `GET /public/runs` reads `openrsi-playtest/runs/*/feed-item.json` sorted
    newest-first (`created_at`, tie-broken by `evaluation_id`), deduplicates
    `problem_versions` per `(id, release)`, computes deterministic
    `problem_version = sha256(canonicalJson(problems))`, and emits
    `{ protocol: "openrsi-public-runs-v1", problem_version, problem_versions, items, next_cursor }`
    (`parseRemoteRuns`).

### Operational notes for `openrsi-draft-feed`

- **Workspace-only privacy by default:** Because researchers and solvers view the
  built-in Playtest Dashboard directly in a signed-in browser on `*.ivyup.io` and
  sibling Project Cloud services read `/public/runs` over the private Fly network
  (`agentc cloud connect <svc> --to openrsi-draft-feed`), `openrsi-draft-feed`
  can remain gated to **Workspace members** without making draft data public.
- **Optional external Yukon Dev preview:** If an external Yukon Dev instance
  (outside the workspace) needs to fetch `${OPENRSI_EVALUATOR_URL}/public/{problems,runs}`
  server-side without cookies (`credentials: "omit"`), toggle
  **Cloud → `openrsi-draft-feed` → Settings → Access → Anyone with the link** and
  point `OPENRSI_EVALUATOR_URL` at the `*.ivyup.io` origin.
- **In-place redeploys while suspended:** `fly.toml` sets
  `[deploy] strategy = "immediate"` so UI/server upgrades replace the existing
  1 machine in-place (`0` extra machines). If the machine has auto-suspended
  (`asleep`), wake it via `agentc cloud stop` followed by `agentc cloud start`
  before running `agentc cloud deploy` so Fly boots the updated image immediately.

### Graduating a challenge to `openrsi-problems`

Because drafts on Ivy Drive already use the exact `openrsi-problem-v1` directory
layout and pass `script/problem.py check --runtime docker --local-only`,
graduating a stabilized challenge requires zero package or harness adapter
changes: copy the validated folder into `beta/<problem-id>/` or
`problems/<problem-id>/` in this repository, run `make check` and full packaging
validation (see [Authoring guide](authoring.md) and
[Preparation and delivery contract](check-contract.md)), and open a pull request
for review and hosted verifier qualification.
