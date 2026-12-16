---
name: create-openrsi-problem
description: Create or revise an OpenRSI problem from an idea or existing challenge, with a concise task, trusted local evaluator, dependencies, reference harness and source-review evidence. Use for problem authoring, not solving a problem or publishing releases.
---

# Create an OpenRSI problem

Work in `Layr-Labs/openrsi-problems`. Reuse an existing source folder, feature
branch and PR; preserve unrelated edits. If the user supplies separate authoring
tools, use them without relocating the source. Read that checkout's `README.md`,
`docs/authoring.md`, `docs/importing.md` and `docs/check-contract.md`; inspect
`script/problem.py --help` before choosing commands.

For a new contribution, use `beta/<problem-id>/` and read `beta/README.md` for
the source PR checklist. Keep an existing problem in its registered folder unless
the user requests a move. A merged source PR does not publish a problem release.

## Establish the problem

OpenRSI evaluates **participant harness → candidate artifact → trusted evaluator**.
The harness's claimed score and an upstream hosted grader are not the evaluation
path. Resolve these from authoritative sources or, for a new idea, propose them:

- Starting inputs and which files participants may change.
- Required candidate files, correctness rules and rejection conditions.
- Instances/seeds, score formula, unit, aggregation and direction.
- Required tools, runtime capabilities and resource limits.
- Source revisions and license/redistribution status.

Summarize this contract briefly and continue. Ask only for essential missing or
contradictory rules, or confirmation of scoring changes. OpenRSI uses a finite,
nonnegative scalar with an explicit `minimize` or `maximize` direction in
`environment.json`. Preserve the original score and direction; confirm any
mapping needed for signed or multiple objectives. A run budget limits execution,
not the score.
Do not add a generality requirement or require an existing solution unless the
task calls for it. For Yukon-specific track/manifest interpretation, use the
`import-yukon-to-openrsi` skill when available.

## Implement a small package

Use current repository formats; `init` creates an example that must be replaced.
Keep the run statement focused on what to produce and how it is judged.
Separate harness-author constraints, development commands and review status.
Provide a baseline in the starting workspace when one exists.

Use `problems/ecdsa.fail` for an isolated preparation stage producing data for
the trusted scorer. If a grader must execute candidate native code, use the
platform API in `docs/protected-stages.md` and `examples/protected-stages/`.
Keep simulator state and score computation outside candidate execution.
Do not weaken isolation to obtain a passing check. Distinguish invalid candidates
from broken infrastructure; preserve upstream evaluator assurance gaps.

Pin upstream sources and dependency recipes instead of copying large source
trees, generated fixtures or binary caches. Prefer verified official toolchain
and library caches where compatible. Keep them immutable to candidates.
Verify the actual target architecture; an upstream CI host is not a requirement.
Record native versus emulated testing and missing runtime capabilities.
Include a valid `content/problem/presentation.json` for every problem under
`problems/<id>/` (optional in `beta/` and `examples/`), and keep non-execution
baseline files under top-level `baselines/<problem-id>/` instead of inside
`problems/` or `beta/`.

### Author a research track (`track.json`)

When reusing an immutable published problem or prepared package under new run
caps or hosted runtime overrides without creating a second evaluator, create
`problems/<track-id>/track.json` instead of `definition.json` (see
`problems/ecdsa-sprint/track.json` and
`docs/check-contract.md#hosted-runtime-and-research-track-resources`):

- Set `"schema_version": 1`, `"kind": "research-track"`, `id`, `title`,
  `description`, `problem` (`id`, `release`, `contract_sha256`), and
  `run_limits` (`max_seconds` integer 1–21600, `max_model_credits` finite
  number >0–200, optional `max_model_tokens`).
- Pin `problem.contract_sha256` to the canonical SHA-256 of the single-element
  contract array (`packages/<id>/<release>/problem-set.json` for a prepared
  package, or `content/problem/releases/<release>.json`'s `problems` array for
  a release contract).
- Add an optional `runtime` block (`workspace`, `evaluation`, `vm_tier`) only
  for fields that override the bound problem.
- Validate offline with:

```sh
uv run --locked python script/problem.py validate problems/<track-id>
# Add --problem-dir PATH when disambiguating or validating runtime overrides against a local package.
```

### Pin external upstream source (`script/pinned_source.py`)

When upstream files should not be committed directly (large tree, unresolved
license, or private/restricted repository), add `upstream.lock.json` (`repository`,
40-hex `revision`, `excluded`, 64-hex `tree_sha256`) and a thin `develop.py`
calling `script/pinned_source.py` (`prepare`, `write_trees`, `main`; see
`beta/consensus-fast-full/develop.py`). `pinned_source.prepare` reads committed
Git archive bytes without executing upstream code, writes `SOURCES.json`, and
refuses to overwrite modified materialized trees or inventories.

Materialize and run locally with:

```sh
python3 <problem-dir>/develop.py --upstream /path/to/checkout prepare
python3 <problem-dir>/develop.py validate
```

Know when private/external upstream source is vs isn't needed:

- **Not needed:** authoring-CLI `validate` on problems/tracks without external
  trees, `script/pinned_source.py` unit tests (`test_pinned_source.py` uses a
  synthetic local Git repo), and `make check` / `make verify` (which explicitly
  records the single Consensus adapter skip when its upstream directory is
  absent).
- **Needed:** materializing generated workspace/fixture overlays via
  `develop.py prepare`, running full adapter unit tests against upstream files,
  and running `develop.py validate`, `run-draft`, or `check` on that problem.

## Test and retain useful evidence

Use the documented preparation helper when resources need materializing.
From the tools checkout, a typical local workflow is:

```sh
uv run --locked python script/problem.py validate /absolute/path/to/problem
uv run --locked python script/problem.py check /absolute/path/to/problem \
  --runtime docker --local-only --output local/problem-check-1
```

For a new, expensive evaluator, use `run-draft` to establish one real baseline
before starting the full fixture suite. Exercise a valid candidate, invalid and
missing candidates, repeated scoring, and a reference harness that actually
writes a candidate. Use the real compiler/solver/simulator; a mock or unit test
does not establish end-to-end success. Run relevant repository regression checks.

Keep outputs outside the problem folder and source/tools unchanged during
checks. Diagnose the first failure before retrying. Reuse caches and avoid
duplicate runs. Offline grading needs no paid solver run or publication export.
Retain the strongest complete reports and necessary logs with their source/tool
hashes. Label older evidence explicitly; even a prose edit changes the source
hash. Never relabel an old report as a current pass.

## Review and handoff

Use one concise review record outside the hashed problem folder for evolving
status. Before submission, reconcile the statement, README, runtime notes and PR
body with actual results. Remove obsolete "pending" claims, duplicate reports,
interrupted build diaries and unrelated solver experiments from the source PR.
Keep limitations that affect validity, reproducibility or distribution.

For an authorized PR, generate review text with the current CLI when its report
matches the source. Explain any older evidence instead of bypassing freshness
checks. Commit relevant source/tests and compact evidence; check for credentials,
personal paths, generated caches and unnecessary upstream copies before committing.
Update the existing PR. Source review does not authorize merge, release signing,
publication, verifier changes or paid runs.

Terminal-only work needs no manager. For a requested manager draft, follow
`docs/manager-drafts.md`, retain its project ID, register through the CLI and verify
the response. Use the file handoff if access is unavailable. Claim current local
completion only from current checks (and manager `local_complete` when applicable).

Return the source/PR, measured scores, coverage, report location and remaining
gaps. Distinguish source-review readiness, exact-package checks, native hardware,
attestation and publication. When blocked, preserve the work and give one
concrete next action.
