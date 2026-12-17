# Architecture and repository boundaries

Researchers author and playtest autonomous-harness challenges inside Ivy
(`agent-compose`), previewing live score and cost curves on Yukon Dev without
operator syncs, PR merges, or platform OpenRouter re-execution. When a challenge
stabilizes, it graduates via pull request into `openrsi-problems` for
adversarial, platform-attested evaluation on `openrsi-space-verifier` and public
ranking on Yukon.

This page is the system and repository map across problem authoring, execution,
verification, and leaderboard presentation.

## End-to-end flow

```mermaid
flowchart LR
    subgraph Playtest["1. Self-Serve Playtest (Cooperative)"]
        Author["Researcher / Ivy Session"]
        IvyExec["Ivy E2B Sandbox or Project Cloud\n(problem.py check + dungeness run-package)"]
        DraftFeed["Ivy Draft Feed (*.ivyup.io)\n(/public/problems + /public/runs)"]
        YukonDev["Yukon Dev Dashboard\n(/openrsi?draft=...)"]
    end

    subgraph Official["2. Graduated Competition (Adversarial)"]
        ProbRepo["openrsi-problems\n(reviewed PR to main)"]
        CLI["openrsi-space CLI"]
        Verifier["openrsi-space-verifier\n(screening + isolated Dungeness VM)"]
        YukonProd["Yukon Prod Dashboard\n(/openrsi + optional receipt)"]
    end

    Author -->|"draft package + test harnesses"| IvyExec
    IvyExec -->|"Drive outputs"| DraftFeed
    DraftFeed -->|"read-only feed"| YukonDev
    Author -.->|"promote ready package"| ProbRepo
    ProbRepo -->|"pinned package + tools"| Verifier
    CLI -->|"public source + local evidence"| Verifier
    Verifier -->|"verified result"| YukonProd
```

During authoring, Ivy supplies both the workspace and the Docker execution host:
standard challenges (`<= 8` vCPU / `8` GiB) run inside the session or workflow
E2B sandbox's `dockerd`, while heavier evaluators (`<= 16` vCPU / `128` GiB) run
on a Drive-connected Ivy Project Cloud worker. Playtest runs use Ivy's LiteLLM
token gateway, a connected Claude/Codex subscription, or BYOK—removing hosted
verifier syncs and OpenRouter re-execution from the inner loop. Only graduated
challenges enter `openrsi-problems` `main` and the hosted verifier.

## Components and boundaries

| Component | Responsibility |
| --- | --- |
| Ivy session & workflows | Scaffolds `openrsi-problem-v1` drafts on the Ivy Drive, validates packages ([`script/problem.py check`](check-contract.md)), and dispatches playtest runs on E2B or Project Cloud. |
| Ivy model access | Supplies metered platform virtual keys (`agent-compose-llm-gateway`), connected subscriptions, or BYOK to playtest runs without OpenRouter re-execution. |
| Ivy draft feed (`*.ivyup.io`) | Projects Drive run outputs (`result.json`, `usage/events.jsonl`) into the read-only `/public/problems` and `/public/runs` JSON contract consumed by Yukon Dev. |
| Problem rulebook (`openrsi-problems`) | Defines the `openrsi-problem-v1` package schema, offline validation tools (`script/problem.py`), and canonical graduated problems and tracks. |
| Dungeness (`dungeness`) | Single container execution plane (`dungeness run-package`): runs the harness, mediates model and interactive `/evaluate` calls, settles `normalized_usd`, and runs independent final grading across Ivy, local CLI, and verifier VMs. |
| OpenRSI CLI (`openrsi-space`) | Solver CLI and shared pure-leaf contracts for local harness testing and remote submissions against graduated problems. |
| Hosted verifier (`openrsi-space-verifier`) | Authenticates solvers via Yukon, screens untrusted source and builds, leases zero-egress execution VMs, enforces `constraints.json`, and signs official receipts. |
| Yukon (`yukon`) | Hosts account identity and the `/openrsi` leaderboard UI: renders unmerged Ivy draft feeds on Yukon Dev and official verifier feeds plus optional receipts on Production. |

## Repositories

| Repository | Contents |
| --- | --- |
| `Layr-Labs/agent-compose` | Ivy cloud sessions, Temporal step workflows, E2B and Project Cloud (`<= 16` vCPU / `128` GiB) compute, Drive (`fs-gateway`), LiteLLM token gateway, and `*.ivyup.io` draft feeds. |
| `Layr-Labs/openrsi-problems` | Authoritative `openrsi-problem-v1` package contract, validation tooling (`script/problem.py`), and reviewed production/beta problems and `track.json` definitions. |
| `Layr-Labs/dungeness` | Shared containerized execution runtime (`run-package`), native-protocol gateway, `stateless-evaluator-v1` bridge, dual spend ledger, and clean final grader. |
| `Layr-Labs/openrsi-space` | External solver CLI, pure-leaf protocol schemas, Dungeness/Yukon client integrations, and solver documentation. |
| `Layr-Labs/openrsi-space-verifier` | Private hosted verification controller, anti-cheat screening (`source_audit`), isolated EC2 worker fleet, and receipt signing. |
| `Layr-Labs/yukon` | Account identity, self-serve draft registry, receipt publication, and the data-driven `/openrsi` dashboard UI. |

## Playtest vs. production boundaries

| Dimension | Ivy Playtest (Yukon Dev) | Graduated Competition (Yukon Prod) |
| --- | --- | --- |
| **Source of truth** | Researcher's Ivy Drive folder (no PR merge or operator sync). | Reviewed commit on `Layr-Labs/openrsi-problems` `main`. |
| **Execution host** | Ivy E2B sandbox (`<= 8` GiB) or Project Cloud service (`<= 128` GiB). | Disposable zero-egress EC2 VM leased by `openrsi-space-verifier`. |
| **Container runner** | `dungeness run-package` (or `problem.py check` for offline checks). | `dungeness run-package` pinned by commit and `runtime-contract.json`. |
| **Model credentials** | Ivy platform virtual key, researcher subscription, or BYOK. | Platform-funded OpenRouter or Vault/KMS brokered grant. |
| **Cost curve (`normalized_usd`)** | Computed by Dungeness's local gateway against pinned `pricing.yaml` (even on subscriptions/BYOK, where Ivy's gateway records counts only). | Computed and enforced by Dungeness (`normalized_usd` + `billed_usd`). |
| **Trust & screening** | Cooperative author testing; `source_audit` and verifier enforcement profiles skipped. | Adversarial; full credential scan, third-party LLM `source_audit`, and image review. |
| **Dashboard feed** | `https://<draft>.ivyup.io/public/{problems,runs}` loaded via Yukon Dev `?draft=<id>`. | `https://verify.openrsi.space/public/{problems,runs}` fixed in Production env. |

- **One package and execution contract:** Drafts authored in Ivy use the exact
  `openrsi-problem-v1` layout and `dungeness run-package` spec as graduated
  challenges, so graduation requires zero adapter rewrites.
- **One dashboard wire format:** Ivy's draft feed emits the same
  `/public/problems` and `/public/runs` schemas validated by Yukon's `/openrsi`
  board; Yukon requires no per-challenge PR or Ivy-specific chart code.
- **Dev-only draft routing:** Custom draft feed origins (`?draft=<id>`) are
  enabled strictly in Yukon Development/Preview builds; Production binds solely
  to `verify.openrsi.space`.

## Problem ownership and release artifacts

`openrsi-problems` is the canonical source for graduated and shared beta
problems (`problems/<problem-id>/` and `beta/<problem-id>/`). Problem-specific
preparation, statements, reference material, evaluator source, and package
definitions belong here.

Enchantment owns the generic signed-package publisher; Dungeness owns sandbox
execution. The pinned publisher distribution lives under
`tools/problem-publisher/` with byte hashes in `UPSTREAM.json` (and deliberate
divergences listed under `local_changes`; see
[publishing](publishing.md#static-delivery-and-app-handoff)). Update it from its
upstream source rather than maintaining a fork here.

Evaluator images and signed package archives are release artifacts. The
publishing service retains its private signing key; neither keys nor large built
images belong in this repository. A problem that fits the current
package/runtime contract does not require a new VM, while new execution features
still require runtime qualification. Publishing a package and approving it for
attested execution remain separate steps.

## Migration and compatibility

ECDSA's source and publishing adapter were imported from `openrsi-space-dev`;
Echo 42 was imported from Enchantment. [`import-provenance.json`](import-provenance.json)
records the original source revisions, paths, and hashes.

The older v1 client execution interface retains a **generated, frozen
compatibility snapshot** (`script/export-legacy-client-data.py`), not an
editable problem definition. That snapshot is independent of current signed
catalog versions and must not be silently refreshed when a published problem
changes. Any build that changes package bytes or provenance must use a new
release identifier while keeping old content-addressed archives available.

## Solver-facing guidance

Each problem owns `content/problem/authoring.md` for harness-author guidance and
`content/problem/constraints.json` for authoritative public rules (see
[public constraints](authoring.md#public-constraints)). Older packages without
embedded guidance bind exact signed document hashes in
`catalog/legacy-guides.json` (exported via `script/export-client-guides.py`);
never widen hash bindings across versions.

Guidance is explanatory text, not executable policy. The checker accepts finite,
nonnegative scores with `minimize` or `maximize` declared in `environment.json`,
and runtime consumers must preserve that direction.
