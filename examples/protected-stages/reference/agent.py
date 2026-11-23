from pathlib import Path
import os
p=Path(os.environ["OPENRSI_WORKSPACE"])/"answer"
p.mkdir(exist_ok=True)
(p/"program.py").write_bytes(Path("/agent/program.py").read_bytes())
