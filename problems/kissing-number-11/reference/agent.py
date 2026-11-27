from itertools import combinations, product
import json
import os
from pathlib import Path


DIMENSION = 11

task = json.loads(Path(os.environ["OPENRSI_TASK"]).read_text())
answer = Path(task["workspace"]) / "answer"
answer.mkdir(parents=True, exist_ok=True)

points = []
for i, j in combinations(range(DIMENSION), 2):
    for a, b in product((-1, 1), repeat=2):
        point = [0] * DIMENSION
        scale = i + j + 1
        point[i], point[j] = scale * a, scale * b
        points.append(point)
(answer / "points.json").write_text(json.dumps({"points": points}), encoding="utf-8")
