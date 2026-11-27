# Problems verification implementation notes

- Use per-run scratch under the worktree so Colima can bind it into containers.
- The existing package envelope and pinned shared reader govern signed archive replay. The live Enchantment host and verifier have separate qualification paths.
- The Docker containerd store exposes an OCI descriptor ID in `docker load`. Local replay checks that the descriptor points to the config digest in the signed package.
- The score drift proof requires a distinct repeatability failure. Otherwise the seeded wrong score could fail its expected score while a broken repeatability gate went undetected.
- Run-specific image labels bind replay cleanup to this invocation. Ordinary package replays can share digest-addressed images in the local cache.
- On Linux, Docker's archive API restores ownership of scratch directories through a stopped container. Stage-side mode changes can be skipped when a stage times out.
- Echo's first build stays tagged while its export is loaded and the evaluator is rebuilt under the same label. This keeps the first attestation available for the second export. The loop records that export's index and requires a top-level referrer when Docker uses the containerd image store.
- Kissing number v1 caps each integer coefficient at 2⁷⁹ and the file at 512 KiB. The stored score is 868 minus the number of points.
- The grader checks the exact angle limit on every pair of nonzero points. Dividing a point by the positive greatest common divisor of its coefficients preserves its direction and shrinks the products.
- Near-boundary fixtures cover both mixed-sign branches of the exact comparison. Floating-point rounding reverses an acceptance and a rejection in each branch.
- The bundled 594-point AlphaEvolve record retains its source attribution. The separately published 593-point result was checked in memory during authoring.
- The timer drives candidate preparation and scoring through the evaluator commands. It scales the 594-point record near the coefficient cap and extends it to 868 points with different positive multiples of the last direction. In pair order the final original direction meets its first repeat only after all earlier points have been compared.
- The signed catalog holds the exact Echo and kissing deliveries. The display rule stays in the source catalog. The loop checks the displayed count against each evaluated delivery grade, including the reference.

## Kissing grader timing

- The grader scales each nonzero point to a fixed-point unit vector using integer arithmetic. Pairs whose dot products reach the error band use the existing exact angle check.
- Let `C` be the coefficient cap, `S` the unit scale, and `E` the dimension times `C`. A nonzero coordinate has magnitude greater than `1/(3C)` because its product with its conjugate is a nonzero integer. The scaled coordinate approximation has vector error at most `E`. The root scale therefore makes the floor norm greater than `(2E + 1)S`. The triangle inequality bounds normalization error by `(2E + 1)` divided by the floor norm. Flooring adds at most the square root of the dimension divided by `S`.
- Each fixed-point unit vector differs from its exact scaled unit vector by at most `UNIT_ERROR` in Euclidean norm. By Cauchy–Schwarz, the integer dot product differs from the exact scaled dot product by at most `2 * UNIT_SCALE * UNIT_ERROR + UNIT_ERROR**2`. The grader decides directly only when the entire interval lies on one side of the angle limit.
- The verification gate uses five samples on one native CPU and a median under one second. The 0.35-second ARM64 target applies to this optimization run.
