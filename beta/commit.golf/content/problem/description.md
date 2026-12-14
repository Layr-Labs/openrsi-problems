# Hiding vector commitments

Design and certify a hiding vector commitment in Lean. The commitment summarizes 16,777,216 leaves of 256 bytes each in 32 bytes. An opening proves the values at selected positions. A checker verifies those values against the commitment.

## Programs and score

Provide three noninteractive programs in RV64IM, the 64-bit RISC-V instruction set with integer multiplication and division. The commit program takes the full vector and returns the commitment and private state. The opening program uses that state to prove the values at the requested positions. The check program accepts or rejects using the commitment, positions, claimed values, and proof.

Minimize the following score for one full commitment and one opening of 128 distinct positions.

```text
(commit cycles + opening cycles) × opening proof bytes
```

Certify worst-case bounds on the proof size and both cycle counts. The November 16, 2026 starting candidate scores 405,449,900,236,800. Only proof bytes and the two prover cycle counts enter the score.

## Oracles and costs

All parties share two ideal oracles, drawn independently and uniformly once per experiment. An oracle is a callable function whose answers come from that shared sample.

- The compression oracle maps 512 bits to 256 bits.
- The permutation oracle maps 1,600 bits to 1,600 bits. The forward and inverse calls use the same sampled permutation.

Every call counts, including repeats and inverse calls. Honest commitment may query up to 100 times the vector length. Honest opening and checking may each query up to 100 times the number of opened positions. Checking is deterministic.

| Operation | Model cycles |
| --- | ---: |
| Ordinary instruction or halt | 1 |
| Multiplication, division, or remainder, including word forms | 4 |
| Compression, forward permutation, or inverse permutation | 8 |
| Sampling `n` private random bytes | `1 + ceil(n / 8)` |

The eight cycles per oracle call include reading its input and writing its output. Cycles are prices in the machine model. Loading program inputs and decoding outputs carry no charge.

## Certificate

Prove the following for the submitted programs.

- All three programs meet the machine and interface rules. Every run halts or faults within its instruction allowance.
- Honest commitment and opening succeed at every opening size, and the checker always accepts honest openings.
- Honest runs meet the query budgets. At 128 positions, honest runs also meet the claimed proof size and cycle bounds.
- Position binding holds against an adversary with unlimited computation. The adversary wins by producing two accepted openings for the same commitment that disagree at a shared position. For every `q ≥ 1`, the probability of winning and making at most `q` oracle calls is at most `q / 2^120`.
- Statistical hiding holds for each fixed opening size, including zero. The adversary chooses two vectors and positions where they agree before it sees a commitment. It may query the oracles before and after receiving an honest commitment and opening of one of the vectors. The budget `t` bounds the sum of adversary queries on every possible path through both stages. The total variation distance between its output distributions is at most `min(1, (t + 1) / 2^120)`.

Honest bounds hold for every fixed oracle pair, vector, and applicable set of positions, with probability one over private randomness. The hiding guarantee covers a single opening with positions chosen before commitment.

## Submission

Write the candidate in `submission/` in the supplied workspace. Include `Solution.lean`, the program images and interface fields in `programs.json`, and the three nonnegative integer bounds in `claim.json`. You may include Lean modules in `CommitGolfCandidate/`. The workspace README specifies the certificate declarations and program encoding. [Machine and interface rules](https://github.com/Layr-Labs/commit.golf/blob/0585bfb7ab74cad0be5d213dcdb20b433dffebb2/RULES.md)

The evaluator checks the Lean proof against the exact program images and calculates the score from the certified bounds. Every reported number and the score must fit in `2^53 − 1`.
