# Import an existing challenge

An import adapts an existing task and evaluator to OpenRSI. It is not a new
scoring specification. Participants submit harnesses; a harness produces a
candidate; a publisher-owned evaluator checks that candidate locally.

Record any harness-author restrictions as [public constraints](authoring.md#public-constraints)
in `content/problem/constraints.json` and explanatory guidance in `authoring.md`.
Use an empty list when the challenge adds
none; do not inherit ECDSA Fail's general-purpose-harness requirement by copying
its evaluator packaging. Enforcement may live separately in an internal repo.

Record the intended [results display](authoring.md#results-display) with the score,
and carry that choice into the challenge page during import. Group charts by
model; preserve an existing chart unless its replacement was requested.

Start with a challenge URL, source repository or statement in **Create problem →
Import a problem**. Save the brief and copy its agent instructions. The project
ID persists while the agent researches, builds and tests the same source folder.
An incomplete import is still a saved draft, with its failed checks attached.

## Follow the existing evaluator pattern

Read [`problems/ecdsa.fail`](../problems/ecdsa.fail), specifically:

- `definition.json` connects candidate preparation, scoring and research entrypoints.
- `build.sh` compiles and runs candidate code in candidate preparation. It
  exports `ops.bin` as `/work/submission`.
- `Trusted.Dockerfile` builds `eval_circuit` independently, without the user's
  candidate code.
- `score.py` passes the exported circuit to that trusted executable and writes
  `/output/result.json`. It never loads a candidate native library.

This is a useful separation to reuse:

```
harness → candidate source → isolated candidate build → data artifact
                                                        ↓
                                      trusted evaluator → result
```

The circuit is data interpreted by a trusted evaluator. Its compiler and
generator may execute arbitrary candidate code without sharing the scorer's
process or writable files. The same pattern fits answer files, circuits,
certificates, and other formats with an independent checker.

ECDSA Fail is not a drop-in test fixture for the newer offline authoring checker.
Its release process prepares evaluator inputs and it includes an interactive
research endpoint. Inspect those entrypoints; do not assume copying a directory
or passing a final-score test covers that interactive workflow.

## When the evaluator executes the candidate

Some upstream evaluators load candidate native code into the simulation engine.
Putting that whole process in Docker protects the host, but does not protect
the score from candidate code in the same process.

Use [protected stages](protected-stages.md) for that case:

```
trusted scorer/simulator ↔ platform transport ↔ isolated candidate worker
```

The adapter maps the upstream callback API to requests and responses. The
platform owns process isolation, transport, limits, file transfers and cleanup.
The trusted simulator retains authoritative state and validates responses.
Candidate-generated logs, timestamps, verification flags and scores cannot
be authoritative.

For example, Consensus Fast needs the protocol callbacks separated from its
trusted simulator, plus proof/audit/build adapters and its offline Lean
dependencies. This is more work than ECDSA Fail's existing circuit-data boundary.
It does not establish an x86 requirement, and it does not require putting Lean
or consensus-specific logic inside OpenRSI.

Declare callback limits in each stage's `protocol` object. The platform carries
large messages directly: a 1 MiB binary payload encoded as base64 fits a
2 MiB `max_message_bytes` allowance, provided the remaining JSON envelope fits.
There is no requirement to implement custom chunking for that case. Measure
the real scenarios against message size, exchange count, total output and
wall-clock limits. Preserve the upstream timeout semantics; transport overhead
is not automatically equivalent to a candidate's compute time.

## One local check command

From the authoring tools checkout:

```sh
uv run --locked python script/problem.py check /absolute/path/to/problem \
  --runtime docker --local-only --handoff /absolute/path/outside-source/problem-handoff.json
```

Use `environment.json` for pinned dependency recipes and execution requirements.
Preparation runs automatically when needed. Read [the full contract](check-contract.md)
for the source files, paths and result schema.

The check must exercise actual dependencies and grading:

1. A known valid candidate yields a measured score.
2. Invalid and missing candidates are rejected.
3. A reference harness produces a candidate that passes the same evaluator.
4. Fresh repetitions reproduce the expected results.

Retain `report.json`, logs and delivery artifacts. An upstream documented
baseline is an expectation, not a measurement. Failed checks must retain
remaining verification gaps. Do not replace an unfinished adapter with a
constant baseline or silently weaken the scoring rules.

## Save work when the coding session cannot execute it

Neither a browser nor manager access is required to save a handoff:

```sh
uv run --locked python script/problem.py register /absolute/path/to/problem \
  --handoff /absolute/path/outside-source/problem-handoff.json
```

An agent with permission to access localhost imports that JSON using the CLI's
Manager client and `POST /api/problem-project-import`. Do not bypass a session
permission denial. Once access is available, the same project and source folder
can resume. There is no separate dashboard “Check problem” button.

A registered version is immediately selectable in **Create problem → Try a
harness**. The manager builds and runs it directly in Docker; the complete test
suite and a publishable package are not prerequisites. Run evaluator checks from
the CLI after edits, keeping the same project ID. Local runs retain scores,
candidates and logs and never submit remotely.

## Review and runtime qualification

Local draft import, runnable Docker testing, and publication are separate
states. A passing report must refer to the exact source, tools and
runtime tested. Publication checks additionally identify the exact package. Source changes require another check.

Keep licensing, redistribution, evaluator trust and proof-to-executable gaps
visible for review. The released Mac attested VM does not implement protected
stages or an unsigned-draft check interface. A Docker pass cannot establish
Mac compatibility or authorize publication. Review uses the actual tested
artifact through the separate signing and catalog workflow.
