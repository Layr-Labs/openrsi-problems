# Problems verification implementation notes

- Use per-run scratch under the worktree so Colima can bind it into containers.
- The existing package envelope and pinned shared reader govern signed archive replay. The live Enchantment host and verifier have separate qualification paths.
- The Docker containerd store exposes an OCI descriptor ID in `docker load`. Local replay checks that the descriptor points to the config digest in the signed package.
- The score drift proof requires a distinct repeatability failure. Otherwise the seeded wrong score could fail its expected score while a broken repeatability gate went undetected.
- Run-specific image labels bind replay cleanup to this invocation. Ordinary package replays can share digest-addressed images in the local cache.
- On Linux, Docker's archive API restores ownership of scratch directories through a stopped container. Stage-side mode changes can be skipped when a stage times out.
- Echo's first build stays tagged while its export is loaded and the evaluator is rebuilt under the same label. This keeps the first attestation available for the second export. The loop records that export's index and requires a top-level referrer when Docker uses the containerd image store.
- Kissing number v1 caps the magnitude of each integer coefficient at 10¹³ and the file at 512 KiB. The coefficient cap admits the cited integer and square-root-of-two constructions. The approved score offset stays 868, as reported in Cohn and Li's Table 1.1.
- The rounded violation adds the same tiny coordinate to two points already at the angle limit. The excess is its positive square, which float64 loses. The companion valid fixture flips that coordinate's sign in one point.
- A published 604-point packing is far smaller than the 868-point input limit. The timed workload forces every comparison on 868 dense, equal-norm points at the cap. The scoring code normally stops at the first angular violation.
- The signed catalog holds the exact Echo and kissing deliveries. The release-specific display rule lives in the source catalog.
- The unpublished kissing release now checks every distance against the global maximum squared norm. The per-pair regression fixture has a third point with an irrational squared norm and a larger magnitude than either endpoint.
- The coefficient cap of 2⁷⁹ covers both AlphaEvolve witnesses and lets all 868 rows of maximal signed integer pairs fit in 512 KiB as compact JSON. The full scan uses dense unequal-norm points near that cap.
- The newer 594-point fixture contains the coordinates under the notebook's CC BY 4.0 terms and retains the source attribution. The 593-point notebook is a separate release and was checked in memory.
