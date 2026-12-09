# Ideas

Low-friction inbox for early OpenRSI problem concepts, harness proposals, and research directions before they are packaged as executable sources under [`beta/`](../beta/README.md).

## Required opening sections

Every idea, proposal, or problem challenge added to `ideas/` **must start** with these two sections before any architecture or implementation details:

1. **What is the problem that needs to be fixed?** — State the concrete pain point, workflow bottleneck, or failure mode observed in practice (not an abstract wish list).
2. **Why can this idea / problem challenge fix that?** — Explain why this specific mechanism or benchmark challenge directly resolves that pain point and enables better action.

### Minimal template

Create `ideas/<specific-idea-name>.md` starting with:

```markdown
# <Specific Title>

## What is the problem that needs to be fixed?

<Concrete failure mode or user/agent pain point.>

## Why can this idea / problem challenge fix that?

<Why this proposal or benchmark challenge directly addresses that problem.>
```

After those two required sections, include whatever supporting notes are useful (rough architecture sketches, hypotheses, open questions, or an optional candidate OpenRSI evaluator/scoring sketch). No working Docker evaluator is required until graduating the idea to `beta/<problem-id>/` via [`beta/README.md`](../beta/README.md) and [`docs/authoring.md`](../docs/authoring.md).
