import json
from pathlib import Path
correct = Path('/input/submission').read_bytes() == b'42\n'
Path('/output/result.json').write_text(json.dumps(
    {'status': 'evaluated', 'score': 1 if correct else 0}))
