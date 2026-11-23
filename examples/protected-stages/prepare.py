from pathlib import Path
Path("/work/program.py").write_bytes(Path("/input/program.py").read_bytes())
