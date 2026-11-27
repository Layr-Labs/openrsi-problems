from pathlib import Path
from shutil import copyfile


def build(candidate, submission):
    try:
        copyfile(candidate, submission)
    except (FileNotFoundError, IsADirectoryError):
        raise SystemExit(1) from None


if __name__ == "__main__":
    build(Path("/candidate/points.json"), Path("/work/submission"))
