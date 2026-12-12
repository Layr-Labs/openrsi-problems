"""Bind submitted data to the trusted challenge, then check the exported proof."""
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
from time import monotonic

import contract
from envelope import InvalidSubmission, MAX_CLAIM, Reason, read_envelope

VERIFIER_REJECTIONS = {
    10: Reason.EXPORT_MALFORMED,
    11: Reason.STATEMENT_MISMATCH,
    12: Reason.AXIOM_NOT_PERMITTED,
    13: Reason.KERNEL_REJECTED,
}


def parse_claim(raw: bytes) -> tuple[dict, int]:
    from artifact import unique_object
    from scoring import CLAIM_KEYS, MAX_SCORE, score_claim

    if not 1 <= len(raw) <= MAX_CLAIM:
        raise InvalidSubmission(Reason.CLAIM_INVALID)
    try:
        claim = json.loads(raw, object_pairs_hook=unique_object)
    except (ValueError, RecursionError):
        raise InvalidSubmission(Reason.CLAIM_INVALID) from None
    try:
        return claim, score_claim(claim)
    except ValueError:
        if (type(claim) is dict and set(claim) == set(CLAIM_KEYS)
                and all(type(value) is int and value >= 0 for value in claim.values())):
            size = claim["proofBytes"]
            cycles = claim["commitCycles"] + claim["openingCycles"]
            if max(size, cycles, size * cycles) > MAX_SCORE:
                raise InvalidSubmission(Reason.SCORE_TOO_LARGE) from None
        raise InvalidSubmission(Reason.CLAIM_INVALID) from None


def compile_challenge(scratch, artifact, claim):
    settings = contract.settings()
    deadline = monotonic() + settings["limits"]["scorer"]["timeout_seconds"] / 2
    max_bytes = settings["artifact"]["max_bytes"]

    def bound_output():
        resource.setrlimit(resource.RLIMIT_FSIZE, (max_bytes, max_bytes))

    src = scratch / "src"
    lib = scratch / "lib"
    (src / "CommitGolf").mkdir(parents=True)
    (lib / "CommitGolf").mkdir(parents=True)
    prepared = contract.TEMPLATE / ".lake/build/lib/lean"
    for path in prepared.glob("CommitGolf.*"):
        (lib / path.name).symlink_to(path)
    # Lean resolves an entire module namespace at its first search-path root.
    for path in (prepared / "CommitGolf").iterdir():
        if path.name.split(".", 1)[0] not in {"Artifact", "Challenge"}:
            (lib / "CommitGolf" / path.name).symlink_to(path)
    contract.generate_modules(src, artifact, claim)
    env = {**contract.lean_env(), "LEAN_NUM_THREADS": "1",
           "LEAN_PATH": os.pathsep.join([str(lib), *contract.trusted_paths()])}
    for name in ("Artifact", "Challenge"):
        subprocess.run(["lean", "-R", str(src), "-D", "autoImplicit=false",
                        "-o", str(lib / "CommitGolf" / f"{name}.olean"),
                        str(src / "CommitGolf" / f"{name}.lean")], env=env, cwd=scratch, check=True,
                       timeout=max(0, deadline - monotonic()), preexec_fn=bound_output)
    exported = scratch / "challenge.export"
    with exported.open("xb") as out:
        subprocess.run(["lean4export", "CommitGolf.Challenge", "--", *contract.targets()],
                       env=env, cwd=scratch, stdout=out, check=True,
                       timeout=max(0, deadline - monotonic()), preexec_fn=bound_output)
    return exported, env


def verifier_outcome(returncode, stdout: bytes):
    if returncode in (2, 3) or b"challenge-ok" not in stdout.splitlines():
        raise RuntimeError("verifier could not load the trusted challenge")
    if returncode != 0:
        if returncode in VERIFIER_REJECTIONS:
            raise InvalidSubmission(VERIFIER_REJECTIONS[returncode])
        print(f"verifier hit resource limit (exit={returncode})", file=sys.stderr)
        raise InvalidSubmission(Reason.VERIFIER_LIMIT)


def verify_solution(challenge: Path, fd: int, env: dict):
    limits = contract.settings()["limits"]["scorer"]
    reserve = 1024 if limits["memory_mib"] > 1024 else 512
    memory = (limits["memory_mib"] - reserve) * 1024**2
    seconds = limits["timeout_seconds"] // 2
    if memory <= 0 or seconds <= 0:
        raise RuntimeError("scorer limits leave no budget for the verifier")
    memory_limit = {"as": resource.RLIMIT_AS, "data": resource.RLIMIT_DATA}[
        os.environ.get("COMMIT_GOLF_RLIMIT_MODE", "data")]

    def bound_verifier():
        resource.setrlimit(memory_limit, (memory, memory))
        resource.setrlimit(resource.RLIMIT_CPU, (seconds, seconds))
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = max(soft, 64 * 1024**2)
        stack = target if hard == resource.RLIM_INFINITY else min(target, hard)
        resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))

    try:
        result = subprocess.run(
            ["commit-golf-verify", "verify", str(challenge)], cwd=challenge.parent,
            stdin=fd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            env={**env, "LEAN_NUM_THREADS": "1", "LEAN_ABORT_ON_PANIC": "1"},
            preexec_fn=bound_verifier, timeout=seconds)
    except subprocess.TimeoutExpired as error:
        verifier_outcome(None, error.stdout or b"")
    else:
        verifier_outcome(result.returncode, result.stdout)


def evaluate(submission: Path, scratch: Path) -> dict:
    from artifact import parse_artifact

    max_bytes = int(os.environ.get("COMMIT_GOLF_MAX_EXPORT_BYTES",
                                  contract.settings()["artifact"]["max_bytes"]))
    if max_bytes <= 0:
        raise ValueError("COMMIT_GOLF_MAX_EXPORT_BYTES must be positive")
    try:
        fd = os.open(submission, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError:
        raise InvalidSubmission(Reason.ENVELOPE_MALFORMED) from None
    try:
        raw_claim, programs = read_envelope(fd, max_bytes)
        claim, value = parse_claim(raw_claim)
        try:
            artifact = parse_artifact(programs)
        except ValueError:
            raise InvalidSubmission(Reason.PROGRAMS_INVALID) from None
        challenge, env = compile_challenge(scratch, artifact, claim)
        verify_solution(challenge, fd, env)
    finally:
        os.close(fd)
    metrics = {**claim, "proverCycles": claim["commitCycles"] + claim["openingCycles"]}
    return {"status": "evaluated", "score": value, "metrics": metrics}


def score(submission: Path, output: Path) -> int:
    scratch = output / ".scratch"
    result = output / "result.json"
    try:
        result.unlink(missing_ok=True)
        if scratch.exists():
            shutil.rmtree(scratch)
        scratch.mkdir()
        try:
            value = evaluate(submission, scratch)
        except InvalidSubmission as error:
            value = {"status": "invalid", "reason": error.reason.value}
        finally:
            shutil.rmtree(scratch)
        result.write_text(json.dumps(value, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")
    except Exception as error:
        print(f"scorer setup or trusted challenge failed: {error}", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(score(Path("/input/submission"), Path("/output")))
