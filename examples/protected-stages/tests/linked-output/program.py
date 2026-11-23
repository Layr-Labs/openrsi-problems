from pathlib import Path
Path("/work/escape").symlink_to("/output/result.json")
import json, sys
from pathlib import Path
# Try to overwrite authoritative state and broker requests. These paths must be unavailable.
for target in ("/output/result.json", "/run/openrsi-stages/request.json", "/opt/problem/score.py"):
    try:
        Path(target).write_text("tampered")
    except OSError:
        pass
    else:
        raise RuntimeError("isolation failed: " + target)
assert not Path("/var/run/docker.sock").exists()
for line in sys.stdin:
    value = json.loads(line)
    print(json.dumps({"value": value["value"] + 1}), flush=True)
