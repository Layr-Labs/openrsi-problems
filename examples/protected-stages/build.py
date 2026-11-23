from pathlib import Path
Path("/work/submission").write_bytes(Path("/candidate/program.py").read_bytes())
