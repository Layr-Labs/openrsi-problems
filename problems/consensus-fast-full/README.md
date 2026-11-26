# Consensus Fast — full development track

Harnesses produce Lean consensus protocols and correctness certificates. The
trusted evaluator checks the certificate and minimizes simulated latency on the
pinned `consensus-fast-dev-v2` profile. See the [task statement](content/problem/description.md)
and [protected-stage adapter](stages/README.md).

**Incomplete draft:** no final local baseline score or repeated end-to-end pass.
The upstream expected baseline is **61,459,150 ns**, not a local measurement.
[Development evidence and remaining work](../../docs/drafts/consensus-fast-full/README.md)
are maintained on the same source PR.

## Develop

From the repository root:

```sh
python3 problems/consensus-fast-full/develop.py validate
python3 -B -m unittest discover -s problems/consensus-fast-full/unit_tests -v

# Full offline evaluation; requires Docker and can take substantial time.
python3 problems/consensus-fast-full/develop.py check \
  --runtime docker --local-only --no-register
```

`develop.py` recreates the starting workspace and test candidates from **one**
[pinned upstream baseline](content/problem/resources/upstream/submission).
[Three small overlays](fixtures) define invalid cases; `expected-trees.json`
records hashes of the original complete fixtures. Preparation executes no
upstream code and refuses to overwrite edited or unexpected generated files.

All commands forward to the repository's `script/problem.py` after preparation;
options are unchanged. Use `develop.py prepare` before invoking that CLI directly
or registering a fresh checkout with the manager. Generated directories are
ignored by Git but included in the checker snapshot and source hash. The harness
and evaluator still receive the original complete files.

## Sources and limits

- [Challenge](https://yukon-dev.vercel.app/eigenlabs-consensus-fast-full);
  [upstream pin](https://github.com/Layr-Labs/consensus-fast-dev/tree/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b).
- [Source hashes, exclusions and license status](content/problem/resources/SOURCES.json).
  The upstream baseline, grader, simulator and formalization remain vendored
  unchanged. Redistribution permissions are unresolved; internal source review
  does not authorize wider distribution.
- [Runtime evidence and qualification gaps](RUNTIME.md). Native Linux ARM64 Docker
  builds succeeded; full grading, Mac attested execution and publication size
  remain unqualified. Upstream proof-to-executable and imported-proof-object
  trust gaps remain open.
