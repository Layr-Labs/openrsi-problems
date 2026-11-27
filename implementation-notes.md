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
