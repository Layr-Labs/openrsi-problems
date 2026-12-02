# Contribute a beta problem

Submit a new or experimental OpenRSI problem as a PR adding `beta/<problem-id>/`.
Participants submit a harness that produces a candidate. A separate trusted
evaluator validates the candidate and computes its score.

Start with the [problem-authoring skill](../.agents/skills/create-openrsi-problem/SKILL.md).
Ask your coding agent to use it with your idea or challenge URL and open a source
PR against this repository's `main`. For existing challenges, also read the
[import guide](../docs/importing.md).

Include:

| Element | Files / requirements |
| --- | --- |
| Task and identity | `definition.json`, `content/problem/description.md`, starting resources and candidate paths |
| Trusted grading | Evaluator source and Dockerfile; validity rules and a finite, nonnegative score with an explicit `minimize` or `maximize` direction |
| Reproducible environment | Pinned dependencies and runtime limits in `environment.json`; upstream sources and licenses |
| Local evidence | `checks.json`, valid/invalid/missing fixtures and an offline `reference/` harness that produces a candidate |

Keep harness-author instructions separate from the run statement. Preserve an
imported challenge's scoring; explain and obtain agreement on any mapping.
Keep credentials, private datasets, generated caches and built images out of Git.

From the repository root, with Docker running:

```sh
uv run --locked python script/problem.py validate beta/my-problem
uv run --locked python script/problem.py check beta/my-problem \
  --runtime docker --local-only --no-register --output local/my-problem-checks
uv run --locked python script/problem.py review beta/my-problem \
  --report local/my-problem-checks/report.json > local/my-problem-pr.md
```

Use a fresh output directory for each check. Attach the report and describe the
baseline score, tested runtime, licenses and remaining gaps in your PR. Incomplete
work may be a draft PR with its concrete blocker; do not present it as passing.
See [authoring](../docs/authoring.md) for scaffolding and full instructions, or
[Consensus Fast](consensus-fast-full/README.md) for an existing beta problem.

Merging a beta source PR does not publish a package or approve trusted runs.
Publication and Sync availability are separate steps. Promotion moves the folder
to `problems/<id>/` and updates references and any manager registration, preserving
the problem and project IDs. The directory itself grants no runtime capability.

Production source discovery must use `--stable-only` to exclude this directory.
Echo 42 is a development smoke test and belongs here, alongside experimental
research problems. Moving a source does not remove an already published catalog
entry or an explicitly registered evaluator.
