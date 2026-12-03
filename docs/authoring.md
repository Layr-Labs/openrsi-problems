# Create and test a problem

Open this repository as the project in your coding app, or start a terminal
agent from its root. Problem-specific code and tests live here. The local
manager consumes published packages. Problems that fit the runtime's supported
execution contract need no problem-specific endpoint or VM rebuild. New execution
facilities, such as protected stages, require separate runtime support.

Python 3.11+ runs the authoring CLI. Start Docker for execution checks; the
examples use Linux ARM64 images and make no model calls.

For dependency preparation and end-to-end local validation, run:

```sh
uv run --locked python script/problem.py check problems/my-problem --runtime docker --local-only
```

This builds Docker images directly, tests fixtures and the reference harness,
and retains a report and logs. It needs no Mac app, selected VM, signing key or
publication archive. Register the folder in the manager to try another harness
before the full suite passes. Repeat registration after source edits.

Publication packaging is separate: omit `--local-only` when preparing the exact
archive for publisher review. See [the delivery contract](check-contract.md).

## Import a challenge with one handoff

The manager's **Import a problem** flow accepts a challenge link or existing
statement. Technical fields are optional. Its generated handoff asks the coding
agent to research the sources, adapt the evaluator, and save a draft and test
reports. Read the [import guide](importing.md) for the ECDSA Fail pattern and
protected-stage alternative. Opening a PR, signing and publication are separate
actions that require an explicit request.

**Participants submit harnesses. A harness produces a candidate. A separate
trusted evaluator grades that candidate locally in OpenRSI.** Keep these
roles explicit even when the upstream challenge accepts candidate programs
directly. The upstream hosted grading service is not OpenRSI's evaluation
path, and a score claimed by a harness or candidate is not authoritative.

The coding agent should follow the original statement, source and evaluator
documentation, preserve source links and licenses, and handle routine
implementation and dependency decisions itself. Ask the creator only about
essential missing or conflicting rules, or a proposed scoring change. Do not
turn source research into another form for the creator to fill out. If access
or a dependency truly blocks progress, preserve the work and report the
specific blocker with evidence.

### Verify the local target before adapting the evaluator

Inspect `docker info`, the problem's `environment.json`, and the built images'
OS and architecture. Use the native Linux target when dependencies support it.
Mac VM compatibility is a separate publication/attestation qualification step.

An upstream grader's x86/amd64 host or CI runner does **not** establish an x86
requirement for the problem. Inspect source, build scripts and dependencies,
try a native build for the verified local target, and inspect the built
images' `Os` and `Architecture`. Adapt portable evaluator code without changing
the challenge's correctness or score semantics. Declare an architecture
blocker only with a specific required binary, instruction or dependency and
a reproducible local build/run failure.

Run a reference harness that generates a candidate and sends it through the
real local trusted evaluator, including the relevant compiler, solver or
simulator. A mock or grader-only test does not establish this complete path.
Record the runtime identity, evidence paths and test commands in the PR.
Docker authoring checks are not measured VM qualification: compare actual
runtime contracts and limits, run additional local integration checks where
available, and state precisely what remains unverified.

## 1. Create a draft

Use `beta/<problem-id>/` for an experimental problem. The CLI accepts either
source location; replace `problems/my-problem` below with your chosen path.
Promotion moves the existing folder and updates references; it does not change
the problem ID, publish a release or qualify another runtime.

```sh
git switch -c problem/my-problem
python3 script/problem.py init problems/my-problem --id my-problem --title "My problem"
```

This creates a working **addition-chain example**. Replace its statement,
evaluator, fixtures and reference harness together with your actual problem.
It is a starting point, not an automatically generated research challenge.
Choose a fresh release identifier when changing an already published version.

The folder contains:

- `definition.json`: problem identity and the evaluator's build/score commands.
- `content/problem/description.md`: task statement visible during execution.
- `content/problem/presentation.json`: optional chart preset and display labels.
- `content/problem/authoring.md`: guidance for harness authors.
- `content/problem/constraints.json`: versioned public rules and exceptions.
  New problems should include this file even when its constraint list is empty.
- `Dockerfile`, evaluator source: Linux ARM64 evaluator, pinned base image.
- `checks.json`, `tests/`: expected outcomes for valid and invalid candidates.
- `reference/`: a small, offline `openrsi-exec-v1` harness.

Only `content/problem/` and `content/workspace/`, plus the built evaluator,
enter the published package. Local fixtures and reference implementations
remain review sources. Do not put private held-out answers in public source.
The CLI rejects symlinks, special files, `.env` and key files.

### Public constraints

Declare additional rules in `content/problem/constraints.json`, separate from the
task statement consumed during execution:

```json
{
  "schema_version": 1,
  "constraints": [
    {
      "id": "example-harness-rule",
      "version": 1,
      "scope": "harness",
      "rule": "State the restriction precisely.",
      "exceptions": ["State any allowed exception."]
    }
  ]
}
```

Each rule has a unique ID within the problem, a positive integer version, a
`harness` or `candidate` scope, and nonempty rule text. `exceptions` is optional.
Harness scope includes submitted source, prompts, configuration, dependencies
and built images. Candidate correctness and scoring remain the evaluator's
responsibility; do not duplicate the task's complete validity specification here.
Keep `authoring.md` guidance consistent with the declared rules. Existing
`authoring.json` files are compatibility summaries for older dashboard readers;
they link to the Markdown guidance and authoritative constraints, not a second
rule definition. New problems need no JSON guidance file.

Use `"constraints": []` to declare no additional problem-specific restrictions;
platform security rules and evaluator checks still apply. Missing metadata is
legacy/unspecified, not an assertion that no restrictions apply. Do not copy
ECDSA Fail's general-purpose-harness rule into another problem unless its author
requires it. Echo 42, Consensus Fast and the starter examples have empty lists.

An enforcement implementation may be public or operator-controlled and private.
Its deployment must bind the exact problem source/version and constraint
ID/version to an approved implementation and configuration. Do not put private
review prompts, corpora, model credentials or operator budgets in this file.
Required enforcement that is unavailable must block admission, not silently pass.
This metadata and CLI validation declare rules only: they do not implement
verifier dispatch, source/image review, or approval. A Docker evaluator check
does not establish compliance with harness constraints.

Increment the constraint version when changing its rule or exceptions, and use a
new problem release when publishing changed content. Existing signed releases
and their enforcement bindings are not changed by editing source.

### Results display

Declare the chart in `content/problem/presentation.json`, alongside the statement.
For Echo 42:

```json
{
  "runChart": { "preset": "comparison", "groupBy": "model" },
  "metricName": "Correctness score",
  "precision": 2
}
```

`comparison` plots one official result per run against total model cost.
`optimization` plots verified checkpoints against cumulative model cost; without
checkpoints the chart explicitly falls back to comparison. Both group by model.
Optional `runChart.format` is `number`, `compact` or `fraction-percent`; `runChart.scale` is
`linear` or `log`. `metricName` and `precision` (0–8) change labels and formatting.
Scores, direction and units still come from the evaluator contract.

The authoring CLI validates this file. Repository sync includes it as
`sources[].presentation` in the public problem catalog, which the OpenRSI
preview reads to select and format the shared chart. For local editing, set
`OPENRSI_PROBLEMS_DIR` to this checkout; the preview rereads these files on refresh.
Missing presentation leaves the history visible without inventing a chart.
ECDSA selects `optimization` with a logarithmic score scale and compact numbers
in `problems/ecdsa.fail/content/problem/presentation.json`. Its trusted research
curve is normalized to score/cost checkpoints. It uses the same renderer as Echo;
another optimization problem needs only the same input shape and preset.
Problem names never select chart code.

For a separately imported Yukon page, these fields map to
`presentation.results`; a Pareto track additionally binds `runChart.objective`
to its imported score objective. That page-import step remains separate from the
OpenRSI catalog preview. Presentation changes never change scoring semantics.

## 2. Validate and test locally

```sh
python3 script/problem.py validate problems/my-problem
python3 script/problem.py check problems/my-problem --runtime docker --local-only --output local/my-problem-checks
```

`validate` checks source shape without Docker or publishing keys. `check --local-only` takes
a temporary source snapshot, builds evaluator and reference images, runs the
reference harness, and evaluates each fixture and the harness output twice in
fresh containers. It writes a JSON report and returns a nonzero exit status
when a check fails. Generated reports must live outside the problem folder.
Source changes during testing fail the check; changes afterward invalidate
the report for review.

The older `test FOLDER --report FILE` command uses this same local checker.
It saves a report at `FILE` and retains logs in an adjacent, uniquely named
check directory recorded as `delivery`. Configure stage deadlines in
`environment.json`; the former `test --timeout` override is no longer supported.
Old `local-draft-checks` reports need a fresh check before review.

Candidate preparation reads `/candidate` and writes `/work/submission`.
After it exits, only that regular data file crosses to the fresh scorer as
`/input/submission`. The scorer writes `/output/result.json`:

```json
{"status": "evaluated", "score": 5}
```

or `{"status": "invalid", "reason": "..."}`. Valid scores are finite,
nonnegative scalars. The problem declares `score.direction` as `minimize` or
`maximize` in `environment.json`; the default is `minimize`. The harness does not supply the
trusted score. Optional `metrics` can explain evaluation. Crashes/timeouts of
the trusted scorer are failures, not expected invalid answers.

Echo 42 retains its existing convention: correct output returns score 1,
wrong output 0. Its v3 metadata declares `maximize`; the scorer and existing
published releases are unchanged. The addition-chain example declares `minimize`.
Preserve an imported challenge's score and declare its direction explicitly.

These are **local development checks**, not attested runs. Docker can fetch
pinned base images; declared dependency downloads are verified by hash. Build
steps and evaluator containers have no network. `environment.json` declares
execution resources and capabilities. Containers and temporary snapshots/tags
are cleaned up; Docker retains reusable build layers. Reports and candidates
remain available for diagnosis. No image export limit applies to this local path.

Local runs do not implement the interactive research evaluation endpoint.
Publication and attestation qualification remain separate operator actions.

## 3. Submit a GitHub PR for review

```sh
python3 script/problem.py review problems/my-problem \
  --report local/my-problem-checks/report.json > local/my-problem-pr.md
```

Fill in the research question, licenses and scoring explanation in the
generated PR text. Review the source and include the JSON report in the PR
description (or attach it), then commit just the problem source and tests:

```sh
git add problems/my-problem
git commit -m "Add my-problem source and local checks"
git push -u origin HEAD
gh pr create --repo Layr-Labs/openrsi-problems --base main \
  --title "Add my-problem" --body-file local/my-problem-pr.md
```

The manager's generated instructions authorize local implementation, registration
and testing. Open the source PR when the author requests publication review.
Return its link, source folder, actual test report and remaining qualification gaps.
There is no new HTTP submission API. GitHub is the source review interface.
A report is reproducible author evidence, not trusted attestation; reviewers
must inspect and rerun the code.

After review and merge, an operator follows [Publishing](publishing.md) to
build and sign an immutable release, update the catalog and arrange verifier
approval. Draft checks do not change the public catalog, publish scores, or
make a problem eligible for official attested runs.
