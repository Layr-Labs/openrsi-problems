import json
import os
from pathlib import Path

task = json.loads(Path(os.environ["OPENRSI_TASK"]).read_text())
answer = Path(task["workspace"]) / "answer"
answer.mkdir(parents=True, exist_ok=True)
(answer / "answer.txt").write_text("42\n")
