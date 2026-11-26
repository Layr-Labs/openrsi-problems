from pathlib import Path
from shutil import copyfile

try:
    copyfile(Path("/candidate/points.json"), Path("/work/submission"))
except FileNotFoundError:
    raise SystemExit(1)
