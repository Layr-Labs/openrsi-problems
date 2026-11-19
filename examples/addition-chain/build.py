from pathlib import Path

# Candidate preparation produces data; the separate scorer decides validity.
Path("/work/submission").write_bytes(Path("/candidate/chain.json").read_bytes())
