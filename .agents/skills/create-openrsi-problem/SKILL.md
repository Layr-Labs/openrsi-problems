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
