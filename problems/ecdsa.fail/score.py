"""Publisher-owned ECDSA result adapter; never runs candidate binaries."""
import json
from pathlib import Path
import subprocess

Path('/output/ops.bin').symlink_to('/input/submission')
status = subprocess.run(['/opt/trusted/eval_circuit']).returncode
rows = Path('/output/results.tsv').read_text().splitlines()
fields = rows[0].split('\t') if len(rows) == 1 else []
if len(fields) != 8 or fields[6] not in {'OK', 'FAIL'} or not fields[5].isdigit():
    raise ValueError('Invalid scorer bookkeeping')
metrics = {'scorer_status': fields[6], 'scorer_ops': int(fields[5])}
if status == 1 and fields[6] == 'FAIL':
    result = {'status': 'invalid', 'reason': 'trusted_evaluator_rejected', 'metrics': metrics}
elif status == 0 and fields[6] == 'OK':
    score = json.loads(Path('/output/score.json').read_bytes())
    result = {'status': 'evaluated', 'score': score['score'], 'metrics': metrics}
else:
    raise ValueError('Scorer failed')
Path('/output/result.json').write_text(json.dumps(result, allow_nan=False))
