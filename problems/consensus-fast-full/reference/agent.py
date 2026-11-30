"""Emit the source-supplied baseline. No search, model calls, or score claim."""
import json
import os
from pathlib import Path
import shutil

task = json.loads(Path(os.environ["OPENRSI_TASK"]).read_text())
source = Path(task["problem"]["files"]) / "resources/upstream/submission"
target = Path(os.environ.get("OPENRSI_WORKSPACE", task["workspace"])) / "submission"
shutil.copytree(source, target, dirs_exist_ok=True)
