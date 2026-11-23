import json
from pathlib import Path
from openrsi_stages import Stages, StageFailed

stages = Stages()
def evaluate():
    prepared = stages.run("prepare", {"program.py": "/input/submission"})
    if prepared["status"] != "exited" or prepared["exit_code"] != 0:
        return {"status": "invalid", "reason": "preparation_failed"}
    with stages.start("candidate", {"program.py": prepared["outputs"] + "/program.py"}) as candidate:
        try:
            for value in (0, 41, -3):
                response = candidate.exchange({"value": value})
                if response != {"value": value + 1}:
                    return {"status": "invalid", "reason": "incorrect_response"}
            completion = candidate.finish()
            if completion["status"] != "exited" or completion["exit_code"] != 0:
                return {"status": "invalid", "reason": "candidate_did_not_complete"}
        except StageFailed as error:
            return {"status": "invalid", "reason": error.result["status"]}
    # Only the trusted scorer writes the result and decides its score.
    return {"status": "evaluated", "score": 1}

Path("/output/result.json").write_text(json.dumps(evaluate()))
