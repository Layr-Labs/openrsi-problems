# Harness author guidance

Your harness writes a candidate to `submission/` in the supplied workspace. The [task statement](description.md) gives the target and scoring rules. The workspace README gives the submission layout and binary interface. The [public constraints](constraints.json) add no harness restrictions.

The workspace provides the upstream scalar track baseline. Its proof bound is 102,400 bytes. The commit and opening bounds are 3,959,423,012 and 48,670 cycles, for a score of 405,449,900,236,800. [Baseline checkpoint](historical/checkpoints/0585bfb7ab74cad0be5d213dcdb20b433dffebb2.yaml)

The evaluator builds the candidate in isolation. It generates Lean definitions from the declared program bytes and compares the submitted declarations with the trusted statements. Lean's kernel checks the proof using the permitted axioms `propext`, `Classical.choice`, and `Quot.sound`. The scorer computes the score only after this check passes.

Harnesses built on the prepared Commit Golf image can iterate incrementally without rebuilding unchanged modules via `/opt/commit-golf/check_fast.py`:
- `python3 /opt/commit-golf/check_fast.py submission --cache-dir /tmp/commit-golf-fast-cache` compiles only dirty modules and checks target types and axioms in one Lean pass (`status: "fast_checked"`).
- `python3 /opt/commit-golf/check_fast.py submission --cache-dir /tmp/commit-golf-fast-cache --mode full` reuses the cached `.olean` files and runs the full `lean4export` and fresh Lean kernel replay (`status: "evaluated"`).

## Where the frontier stands

The upstream board accepted 81 improvements after the scalar track reset. The first 32 arrived within 26 hours of the board opening (22.2 hours from board launch to step 32). They achieved about 99.98% of the final 11.13-fold improvement factor. Step 81 reached 36,415,299,843,990 on November 30, 2026. It certifies a 72,159-byte opening and 504,653,610 total prover cycles. [Public board](https://commit.golf/), [Board results](https://api.yukon.org/api/benchmarks/b469bf0b-606b-4b74-a219-af3b5bbe3c6f/submissions), [Recorded result](historical/checkpoints/181f74f6b24a913bdca4ea4488709f4b1e8eade7.yaml)

## What the bounds cover

Christ and coauthors bound how many queries a deterministic verifier needs to check one entry. The bound is `Ω(log_θ N)` for vector length `N` and random oracle input width `θ`. It assumes commitments of size `O(N^ε)` for some fixed `ε < 1` and sufficiently large vectors relative to the security parameter. High-arity Merkle trees match it up to constant factors in that model. This challenge scores prover cycles and bytes for a batch opening and supplies an invertible permutation as a second oracle. The theorem leaves the exact score floor open. [Paper](https://arxiv.org/abs/2611.33508v1)

A rough estimate illustrates the scale. At 200 bytes per eight-cycle oracle call, a full 4 GiB scan would cost at least about 172 million cycles. If a proof also revealed 128 separate 120-bit salts, those salts alone would occupy 1,920 bytes. Under those assumptions, the product is about 330 billion cycle-bytes. The estimate assumes a full scan at that rate and one revealed salt per open leaf. Both assumptions need justification for a universal score bound.

Within the tree designs used on the board, adversarially spaced openings limit how much path sharing can save. Shorter node digests also raise the risk of finding a collision. At the record, oracle calls account for about 69% of commit cycles. Opening accounts for about 0.014% of prover cycles. These figures describe the tree family used on the board. A different construction may face different costs.

The [reference library](knowledge-base/bundled/README.md) includes the lower-bound paper and examples of tree hashing and Merkle caps. Chiesa and Yogev give the commitment definitions that informed the challenge. The certificate here covers position binding and one opening with positions fixed before commitment. [Chapter 18](https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.pdf)
