# Ideas

Low-friction inbox for early OpenRSI problem concepts, harness mechanisms, and research directions before they are packaged as executable sources under [`beta/`](../beta/README.md).

## Contributing an idea

Drop a Markdown file with a specific, descriptive slug:

```text
ideas/<specific-idea-name>.md
```

No strict schema or working evaluator is required here—rough notes, problem seeds, hypotheses, and evaluation sketches are all welcome. Useful details when available:

- **Core thesis / bottleneck:** What failure mode or capability gap does this target?
- **Mechanism or task sketch:** What would a solver harness build or optimize?
- **Candidate OpenRSI grading contract (optional):** How a trusted evaluator could score a candidate artifact (`minimize` or `maximize` a finite, nonnegative scalar) if turned into a `beta/<problem-id>/` package.

When an idea is ready to become an executable benchmark problem, follow [`beta/README.md`](../beta/README.md) and [`docs/authoring.md`](../docs/authoring.md) to build and validate `beta/<problem-id>/`.
