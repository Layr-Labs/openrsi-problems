from pathlib import Path
# This stage may run candidate code. Its output is untrusted data.
Path('/work/submission').write_bytes(Path('/candidate/answer.txt').read_bytes())
