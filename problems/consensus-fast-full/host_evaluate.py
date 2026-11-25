"""Invoke the unchanged pinned grader on an independently provisioned Linux host.

This maintainer adapter is NOT wired into the current OpenRSI container runtime.
It never removes isolation, mounts a Docker socket in a candidate container, or
uses candidate-reported scores. Setup must be completed separately.
"""
import argparse
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from submission_io import decode, encode

ROOT = Path(__file__).resolve().parent


def evaluate(candidate, upstream):
    sources = json.loads((ROOT / "content/problem/resources/SOURCES.json").read_text())
    # --upstream is maintainer-selected trusted infrastructure, never candidate input.
    for item in sources["files"]:
        path = upstream / item["path"]
        if (path.is_symlink() or not path.is_file()
                or hashlib.sha256(path.read_bytes()).hexdigest() != item["sha256"]):
            raise ValueError(f"prepared runtime differs from the frozen source: {item['path']}")
    try:
        raw = encode(candidate)
    except (OSError, ValueError, UnicodeError) as error:
        return {"status": "invalid", "reason": str(error)}
    # The upstream driver writes results/ and scripts/score.json. Serialize
    # uses of this prepared checkout; it must not be shared with other drivers.
    with (upstream / ".openrsi-evaluation.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with tempfile.TemporaryDirectory(prefix="openrsi-consensus-", dir=upstream) as work:
            submission = decode(raw, Path(work) / "submission")
            completed = subprocess.run(
                [sys.executable, str(upstream / "scripts/run.py"), "--mode", "dev",
                 "--submission", str(submission), "--work", str(Path(work) / "run")],
                cwd=upstream, stdin=subprocess.DEVNULL)
            report = json.loads((upstream / "results/evaluation.json").read_text())
            if completed.returncode or report.get("status") != "completed":
                # Do not treat missing infrastructure or trusted-stage failures as
                # an expected invalid answer. Preserve the detailed upstream report.
                if report.get("status") == "policy_rejected":
                    return {"status": "invalid", "reason": "upstream source-policy rejection"}
                raise RuntimeError(f"Upstream evaluation did not produce a score: {report}")
            # scripts/run.py calls the pinned exact proof/identity audit, extracts
            # the certified term, and computes this score from fresh raw simulator
            # records with evaluate.aggregate(), never from the candidate.
            scored = json.loads((upstream / "scripts/score.json").read_text())
            score = scored.get("score")
            if type(score) is not int or not 0 <= score <= 2**53 - 1 or score != report.get("score"):
                raise ValueError("invalid or inconsistent trusted score")
            metrics = scored.get("metrics", {})
            if (metrics.get("profile_id") != "consensus-fast-dev-v2"
                    or metrics.get("verified") is not True
                    or metrics.get("profile_compliant") is not True):
                raise ValueError("unexpected trusted evaluation profile")
            return {"status": "evaluated", "score": score, "metrics": metrics}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--upstream", type=Path, required=True)
    parser.add_argument("--result", type=Path, required=True)
    args = parser.parse_args()
    args.result.unlink(missing_ok=True)
    try:
        result = evaluate(args.candidate.absolute(), args.upstream.resolve())
    except (OSError, ValueError, RuntimeError) as error:
        print(str(error), file=sys.stderr)
        return 3
    args.result.write_text(json.dumps(result, sort_keys=True, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
