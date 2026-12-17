# commit.golf product track

Minimize the cost of committing to a vector and opening 128 selected entries. The
submission includes three RISC-V programs and a Lean certificate of correctness
and security. The November 16, 2026 starting submission scores 405,449,900,236,800
in the upstream verifier. The offline reference harness checks that the initial
workspace still contains those exact files and leaves them in place for grading.

- [Problem statement](content/problem/description.md)
- [Submission guide](content/problem/authoring.md)
- [Runtime and verification](RUNTIME.md)
- [Upstream pin and source digest](upstream.lock.json)

Materialize the gitignored upstream baseline, initial workspace, and candidate
fixtures from a local `Layr-Labs/commit.golf` checkout before running `problem.py`:

```sh
python3 beta/commit.golf/develop.py --upstream /path/to/commit.golf prepare
python3 beta/commit.golf/develop.py validate
```

The builder compiles the candidate in a disposable container. A separate scorer
rebuilds the trusted statement from the delivered program bytes and bounds, then
checks the proof export in a fresh Lean kernel. Only the data envelope crosses
between stages.

The upstream license blocker is cleared (0 unlicensed dependencies; the unused
Sail package is excised during workspace materialization and offline dependency
preparation). Publication still requires building `Dependencies.Dockerfile`
under Docker at this revision and resolving the 2 GiB publication package export
cap.
