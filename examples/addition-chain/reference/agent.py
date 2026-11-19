"""A small breadth-first reference search; no model or network access."""
import json
import os
from pathlib import Path

task = json.loads(Path(os.environ["OPENRSI_TASK"]).read_text())
frontier = [[1]]
while True:
    answer = next((chain for chain in frontier if chain[-1] == 15), None)
    if answer:
        break
    frontier = [chain + [value] for chain in frontier
                for value in sorted({a + b for a in chain for b in chain})
                if chain[-1] < value <= 15]
destination = Path(task["workspace"]) / "answer"
destination.mkdir(parents=True, exist_ok=True)
(destination / "chain.json").write_text(json.dumps(answer))
