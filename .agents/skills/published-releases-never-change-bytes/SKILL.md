---
name: published-releases-never-change-bytes
description: Check that published problem releases never change bytes. Use when changing how the catalog publishes or retires releases, rejects duplicates, or locks writes.
---

# Check that published problem releases never change bytes

Once the catalog publishes a release for a problem, that release must always point to the same package bytes.

If the bytes change, consumers can hold valid signed receipts for different packages under the same problem and release.

The TLC model checker explores the order of publication and retirement in `PublishedReleasesNeverChangeBytes.tla`. The checker reads the duplicate checks and lock boundaries from the Python source.

## Run the checks

Use Python 3.12 and an existing JDK. Set `JAVA_HOME` and `TLA2TOOLS_JAR` if needed. The checker tries the Homebrew JDK and then `PATH` when `JAVA_HOME` is unset. The default jar is `~/.local/share/tlaplus/tla2tools-1.7.4.jar`. The checker requires the v1.7.4 SHA-256 `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`.

```sh
python3.12 .agents/skills/published-releases-never-change-bytes/check.py --facts
uv run --locked --python 3.12 python .agents/skills/published-releases-never-change-bytes/check.py --repro
python3.12 .agents/skills/published-releases-never-change-bytes/check.py
uv run --locked --python 3.12 python .agents/skills/published-releases-never-change-bytes/check.py --prove
```

The real-code modes use the repo's locked dependencies and create a disposable Ed25519 key and a local store. They do not need Docker or a catalog server.

On the current code, the default run exits `1` and reports the known findings, while `--prove` exits `0` when the findings match and the seeded fault is caught.

- Exit 0 means the selected check passed. For `--repro`, it means the real code reproduced the bug.
- Exit 1 means TLC broke a rule or the real or seeded result differed from the expected result.
- Exit 2 means setup failed, `DRIFT`, `OUT OF SYNC`, or a `VACUOUS` pass.
- Use `--only no-retirement` or another configuration name to run one case. Use `--out DIR` with a new scratch directory to retain TLC configurations and logs.

## Code the checks cover

Sync commit `5e18fc5cf1c1ebb5ec8d41e7c6a015ff8ba7c297`.

| Source | Modeled step |
| --- | --- |
| [`problem_delivery.publish`](../../../script/problem_delivery.py#L383-L430) | Opens the store lock, checks verified live rows for the pair, then appends a signed row and replaces the catalog. |
| [Vendored `publish.main`](../../../tools/problem-publisher/publisher/publish.py#L135-L136) | Checks the verified live rows at lines 83–87 and appends and replaces at lines 135–136. A direct call takes no store lock. |
| [`publish-problem.main`](../../../script/publish-problem.py#L91-L112) | Holds the same lock while the vendored subprocess reads and replaces the catalog. |
| [`problem.write_json`](../../../script/problem.py#L54-L58) | Replaces the catalog with a prepared snapshot. |
| [`problem_package.verify`](../../../tools/problem-publisher/shared/problem_package.py#L16) | Verifies the signed live rows that both duplicate checks compare. |
| [Retirement policy](../../../docs/publishing.md#L105-L106) | The operator removes a live row and keeps the archive and approval records. The CLI has no retirement command. |

`--facts` reads five Boolean facts. Both writers check only the live catalog for a duplicate `(id, release)`. The prepared writer and legacy wrapper each hold the exclusive `.publish.lock` from the catalog read through replacement. The direct legacy writer takes no lock. The checker also matches both atomic replacement paths.

The checker matches the ASTs of the publication and replacement functions at the sync commit. It also recognizes the exact removal of the prepared duplicate guard for the seed. Other shapes return `OUT OF SYNC`. The checker compares each file in the table with the sync commit to detect drift. Use `--allow-drift` only after reading their changes. It does not bypass AST matching.

## What the model checks and finds

One store, one target identity, two distinct candidate digests, and one in-flight publish per writer. Either writer can retry. One unrelated live row lets TLC check retirement during a write for another identity. There is no bound on the number of times a state can recur.

The model treats a successful catalog replacement as the publication point. It records every issued mapping at that point because a consumer can keep a signed receipt. Retirement removes a row from the current snapshot and leaves that history intact. The model assumes a valid signing key and package, collision-free digests, and atomic file replacement. It omits filesystem and crash failures, staging-file collisions, catalog size limits, and retirement based on an already stale operator snapshot.

| Configuration | Environment | Does the release keep its bytes? | Generated / distinct, depth |
| --- | --- | --- | --- |
| `retire-republish` | Both CLI writers share the lock. The operator can retire the target row. | Breaks in a 6-state trace | 46 / 36, 6 |
| `no-retirement` | Both CLI writers share the lock. All live rows stay in the catalog. | Holds | 21 / 11, 4 |
| `fix` | Both writers consult durable digest history and the operator holds the same lock during retirement. | Holds | 270 / 114, 9 |
| `unlocked-writers` | The legacy writer runs directly. Live rows stay in the catalog. | Breaks in a 5-state trace | 35 / 27, 5 |
| `unlocked-retirement` | Both CLI writers share the lock. The operator can retire the unrelated row without it. | Holds for the target pair | 74 / 32, 5 |

The unrelated release stays retired in `fix` with the same counts. It reappears in `unlocked-retirement` in a 4-state trace after 22 generated and 20 distinct states. The release changes bytes in the seeded `no-retirement` run in `--prove`, in a 5-state trace after 17 generated and 14 distinct states. TLC stops at the first break, so a broken run's depth equals its trace length. The `no-retirement` witnesses each take 4 states. The `fix` witnesses take 2 to 6 states. These counts come from TLC 1.7.4 with one worker at the sync commit. The default run and `--prove` each take about 11 seconds.

In `fix`, the retired pair can return with the same digest. A different digest is rejected. The same lock must cover the history check, the publication, and retirement. This configuration models the proposed fix.

The passing `no-retirement` run must reach a live conflict rejected by each writer. The passing `fix` run must also reach retirement of either row, a history conflict rejected by each writer, and same-digest republication. Each witness is an intentionally false invariant in a separate TLC run. A witness that TLC cannot reach produces `VACUOUS`.

## How a release can change bytes

Use `/statechart` to read the TLC results. It keeps exploring after a break, so it reports more states than the table above. Follow the shortest trace through the source before calling a rule break a code finding.

1. A publisher reads the live catalog and sees no matching pair.
2. The publisher appends the row for digest A and replaces the live catalog.
3. The operator removes A's row. The archive and signed receipt for A still exist.
4. A publisher reads the live catalog and sees no matching pair.
5. The publisher appends the row for digest B and replaces the catalog. The two receipts now bind one pair to different bytes.

`--repro` checks this sequence with the real prepared publisher. It submits B before retirement as well and expects the live duplicate error. After retirement, the replay verifies the old signed envelope, the new live envelope, and both exact stored archives. The fixture supplies a tiny image export and a synthetic passing report. Signing, report checks, archive extraction, duplicate detection, and catalog replacement use the real code.

With a direct legacy call, both writers can pass the live check before either replaces the catalog. The second replacement can publish a different digest even without retirement. With an unlocked retirement, a writer can read the unrelated row before the operator removes it. The writer's later catalog replacement restores that row while the target release keeps its bytes.

## Update the checks

Use `/maintain-formal-verification-skill` when a covered step changes. Map it to the model before changing the sync commit. Run the baseline and `--prove` on the intended code shape. The proof command checks the real retirement sequence and every baseline configuration. It then removes only the prepared publisher's live duplicate check in a scratch copy. The seeded publisher must accept two signed rows while the first is live. The seeded `no-retirement` run must show that the release changes bytes.
