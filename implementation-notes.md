# Problems verification implementation notes

- This task owns the `claude/openrsi-problems-verify-loop` worktree under `/Users/duy/Documents/build/_worktrees/`. Leave it and its ignored `.verify/` run evidence for coordinator review.
- Colima's Unix socket is local, but the daemon cannot bind the two tested system temp paths. Use per-run scratch under the Docker-shared worktree. Keep the source and published architecture inputs intact.
- The existing package envelope and pinned shared reader govern signed archive replay. The live Enchantment host and verifier have separate qualification paths.
- The Docker containerd store exposes an OCI descriptor ID in `docker load`. The signed v1 envelope carries the guest config digest. The prerequisite commit separates these identities during local replay.
- The pinned ECDSA scorer's source derives its point pairs from a hash of submitted operations. Its diagnostic uses equivalent circuits, requires a repeated control, and compares the first expected point. The necessary local Dungeness snapshot is missing blobs, so the prepared-scorer witness is pending.
- The score drift proof requires a distinct repeatability failure. Otherwise the seeded wrong score could fail its expected score while a broken repeatability gate went undetected.
- Run-specific image labels bind replay cleanup to this invocation. Ordinary package replays can share digest-addressed images in the local cache.
