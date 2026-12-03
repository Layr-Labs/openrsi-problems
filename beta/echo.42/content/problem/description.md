# Echo 42

A smoke test for harness execution without model calls.

Write `42` followed by a newline to `answer/answer.txt`. The publisher’s evaluator checks the output.

Exact output `42\n` scores **1**; other file contents score **0**. Higher is better.
A missing or prohibited candidate is rejected without a score. The starting
workspace contains `0\n`, which scores 0.

The [display configuration](presentation.json) selects a **result comparison** chart: correctness score versus total model
cost (USD), grouped by model. Each point represents one graded run.
