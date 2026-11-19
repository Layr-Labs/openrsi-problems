# Create and test a problem

Open this repository as the project in your coding app, or start a terminal
agent from its root. Problem-specific code and tests live here. The local
manager consumes published packages; it does not need a new endpoint or a VM
rebuild for each problem.

Python 3.11+ runs the authoring CLI. Start Docker for execution checks; the
examples use Linux ARM64 images and make no model calls.

## 1. Create a draft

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
- `content/problem/authoring.json` (optional): separate instructions for harness
  authors, such as a challenge-specific generality requirement.
- `Dockerfile`, evaluator source: Linux ARM64 evaluator, pinned base image.
- `checks.json`, `tests/`: expected outcomes for valid and invalid candidates.
- `reference/`: a small, offline `openrsi-exec-v1` harness.

Only `content/problem/` and `content/workspace/`, plus the built evaluator,
enter the published package. Local fixtures and reference implementations
remain review sources. Do not put private held-out answers in public source.
The CLI rejects symlinks, special files, `.env` and key files.

## 2. Validate and test locally

```sh
python3 script/problem.py validate problems/my-problem
python3 script/problem.py test problems/my-problem --report local/my-problem-checks.json
```

`validate` checks source shape without Docker or publishing keys. `test` takes
a temporary source snapshot, builds evaluator and reference images, runs the
reference harness, and evaluates each fixture and the harness output twice in
fresh containers. It writes a JSON report and returns a nonzero exit status
when a check fails. Generated reports must live outside the problem folder.
Source changes during testing fail the check; changes afterward invalidate
the report for review.

Candidate preparation reads `/candidate` and writes `/work/submission`.
After it exits, only that regular data file crosses to the fresh scorer as
`/input/submission`. The scorer writes `/output/result.json`:

```json
{"status": "evaluated", "score": 5}
```

or `{"status": "invalid", "reason": "..."}`. Valid scores are finite,
nonnegative scalars; **lower is better**. The harness does not supply the
trusted score. Optional `metrics` can explain evaluation. Crashes/timeouts of
the trusted scorer are failures, not expected invalid answers.

Echo 42 retains its existing integration-test convention: correct output
returns raw score 1, wrong output 0. Its fixtures document that behavior
without changing an existing release. Use a minimization score for new
research problems, as the addition-chain example does.

These are **local development checks**, not App Attest runs. Docker builds
can fetch base images, but `RUN` build steps and test containers have no
network. Dependency-heavy recipes should prepare their base image separately.
Execution uses no model credentials, read-only container roots, dropped
capabilities and separate writable work directories. The diagnostic defaults
are 1 CPU, 512 MiB, 128 processes and 60 seconds per stage (`--timeout` accepts
1–1200 seconds); builds have a 10-minute deadline. The local artifact limit is
64 MiB. Containers, source snapshots and temporary image tags are cleaned up;
Docker may retain reusable build layers.

This does not reproduce the measured Mac VM, gateway billing, interactive
research evaluation, or runtime dependency network policy. Include separate
qualification for features your problem depends on. Signing a release and
approving it for attested execution are still operator actions.

## 3. Submit a GitHub PR for review

```sh
python3 script/problem.py review problems/my-problem \
  --report local/my-problem-checks.json > local/my-problem-pr.md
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

Agents should return the passing report and proposed changes for the author's
review before opening the PR unless the author has already authorized submission.
There is no new HTTP submission API. GitHub is the source review interface.
A report is reproducible author evidence, not trusted attestation; reviewers
must inspect and rerun the code.

After review and merge, an operator follows [Publishing](publishing.md) to
build and sign an immutable release, update the catalog and arrange verifier
approval. Draft checks do not change the public catalog, publish scores, or
make a problem eligible for official attested runs.
