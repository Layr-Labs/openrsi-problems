import json
from pathlib import Path

try:
    chain = json.loads(Path("/input/submission").read_bytes())
    valid = (isinstance(chain, list) and 2 <= len(chain) <= 100
             and all(type(n) is int and 1 <= n <= 15 for n in chain)
             and chain[0] == 1 and chain[-1] == 15
             and all(chain[i] > chain[i - 1]
                     and any(a + b == chain[i] for a in chain[:i] for b in chain[:i])
                     for i in range(1, len(chain))))
except (ValueError, TypeError):
    valid = False

result = {"status": "evaluated", "score": len(chain) - 1} if valid else {
    "status": "invalid", "reason": "not_an_addition_chain_for_15"}
Path("/output/result.json").write_text(json.dumps(result))
