"""Check the initial submission and leave it in place for grading."""
import hashlib
import json
import os
from pathlib import Path

submission = Path(os.environ.get("OPENRSI_WORKSPACE", "/workspace/repo")) / "submission"
expected = json.loads(Path(__file__).with_name("baseline.json").read_text())
actual = {}
for path in submission.rglob("*"):
    if path.is_symlink() or not (path.is_dir() or path.is_file()):
        raise SystemExit("The starting submission contains an unexpected entry.")
    if path.is_file():
        with path.open("rb") as stream:
            actual[path.relative_to(submission).as_posix()] = hashlib.file_digest(stream, "sha256").hexdigest()
if submission.is_symlink() or actual != expected:
    raise SystemExit("The starting submission differs from the pinned baseline.")
