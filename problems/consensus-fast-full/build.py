"""Seal candidate Lean sources as data; never accept scores or build products."""
from pathlib import Path
import sys
from submission_io import encode

if __name__ == "__main__":
    try:
        Path("/work/submission").write_bytes(encode(Path("/candidate")))
    except (OSError, ValueError, UnicodeError) as error:
        print(f"Invalid candidate: {error}", file=sys.stderr)
        sys.exit(1)
