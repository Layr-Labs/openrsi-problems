# Problems verification implementation notes

- Use per-run scratch under the worktree so Colima can bind it into containers.
- The existing package envelope and pinned shared reader govern signed archive replay. The live Enchantment host and verifier have separate qualification paths.
- The Docker containerd store exposes an OCI descriptor ID in `docker load`. Local replay checks that the descriptor points to the config digest in the signed package.
- The score drift proof requires a distinct repeatability failure. Otherwise the seeded wrong score could fail its expected score while a broken repeatability gate went undetected.
- Run-specific image labels bind replay cleanup to this invocation: the loop's sweep removes this run's untagged scoped images after each child check and again at the end of the run, so images loaded by a child check that crashed are removed too. Ordinary package replays can share digest-addressed images in the local cache.
- On Linux, Docker's archive API restores ownership of scratch directories through a stopped container. Stage-side mode changes can be skipped when a stage times out.
- Echo's first build stays tagged while its export is loaded and the evaluator is rebuilt under the same label. This keeps the first attestation available for the second export. The loop records that export's index and requires a top-level referrer when Docker uses the containerd image store.
