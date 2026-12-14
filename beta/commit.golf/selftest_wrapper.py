"""Drive the pinned Lean verifier and scorer with a small, Mathlib-free contract."""
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

import contract
from artifact import LAYOUT_FIELDS, PROGRAMS, SIZE_FIELDS, parse_artifact
from envelope import Reason, write_prefix
from score import compile_challenge, score


PROGRAM_TYPES = """namespace CommitGolf

structure Riscv.Image where
  code : List (BitVec 32)
  data : List (BitVec 8)

inductive Program where
  | commit | opening | check

structure Sizes where
  trapdoor : Nat
  proof : Nat

structure Layout where
  message : Nat
  commitment : Nat
  trapdoor : Nat
  indices : Nat
  values : Nat
  proof : Nat

structure Submission where
  sizes : Sizes
  layout : Layout
  image : Program → Riscv.Image
  steps : Program → Nat

end CommitGolf
"""

CERTIFICATE = """import CommitGolf.Programs

namespace CommitGolf

structure Certificate (submission : Submission) (proofBytes commitCycles openingCycles : Nat) : Prop where
  checked : True

end CommitGolf
"""

ENCODING = """namespace CommitGolf.ArtifactEncoding

inductive Packed : Nat → Type where
  | chunk (count payload : Nat) : Packed count
  | join {leftCount rightCount : Nat}
      (left : Packed leftCount) (right : Packed rightCount) : Packed (leftCount + rightCount)

def decode (bits : Nat) {count : Nat} : Packed count → List (BitVec bits)
  | .chunk count payload =>
    (List.range count).map (fun i => BitVec.ofNat bits (payload >>> (bits * i)))
  | .join left right => decode bits left ++ decode bits right

end CommitGolf.ArtifactEncoding
"""

SOLUTION = """import CommitGolf
import CommitGolf.Artifact

namespace CommitGolf.Challenge

noncomputable def submission : CommitGolf.Submission := CommitGolf.Artifact.submission

theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl
"""

INVALID_KERNEL_PROOF = """def certificateType : Prop := {statement}

set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftCoreM do
  let .defnInfo declaration ← Lean.getConstInfo ``certificateType
    | throwError "certificateType must be a definition"
  Lean.addDecl (.thmDecl {{
    name := `CommitGolf.Challenge.certificate
    levelParams := []
    type := declaration.value
    value := .sort .zero
  }})
"""


def compile_module(src, lib, module, source, env):
    relative = Path(*module.split("."))
    file = (src / relative).with_suffix(".lean")
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_text(source, encoding="utf-8")
    subprocess.run(contract.lean_command(src, file, (lib / relative).with_suffix(".olean")),
                   env=env, cwd=src, check=True, timeout=30)


def prepare_template(root):
    lib = root / ".lake/build/lib/lean"
    env = {**contract.lean_env(), "LEAN_PATH": str(lib)}
    for name, source in (
        ("CommitGolf.Programs", PROGRAM_TYPES),
        ("CommitGolf.ArtifactEncoding", ENCODING),
        ("CommitGolf", CERTIFICATE),
    ):
        compile_module(root, lib, name, source, env)
    (root / "lean-path.json").write_text(json.dumps([str(lib)]), encoding="utf-8")
    verifier = root / "verifier"
    verifier.mkdir()
    shutil.copyfile(contract.VERIFIER / "Challenge.lean.in", verifier / "Challenge.lean.in")


def export_solution(root, env, targets, case, proof):
    module = "Solution_" + case
    compile_module(root / "src", root / "lib", module, proof, env)
    return subprocess.check_output(["lean4export", module, "--", *targets],
                                   cwd=root, env=env, timeout=30)


def check_verifier(challenge, env, case, exported, expected):
    result = subprocess.run(
        ["commit-golf-verify", "verify", str(challenge)], input=exported, capture_output=True,
        cwd=challenge.parent, env=env, timeout=30,
    )
    if result.returncode != expected or b"challenge-ok" not in result.stdout.splitlines():
        raise AssertionError(f"{case}: expected verifier exit {expected} after challenge-ok, got "
                             f"{result.returncode}, {result.stdout!r}, {result.stderr!r}")


def check_fastcheck(scratch, env, claim, case, proof, expected):
    fastcheck = shutil.which("commit-golf-fastcheck")
    if fastcheck is None:
        raise AssertionError("Missing pinned executable on PATH: commit-golf-fastcheck")
    src = scratch / "src" / f"FastCheck_{case}.lean"
    olean = scratch / "lib" / f"FastCheck_{case}.olean"
    src.write_text(proof, encoding="utf-8")
    olean.unlink(missing_ok=True)
    result = subprocess.run(
        [fastcheck, str(src), str(olean),
         str(claim["proofBytes"]), str(claim["commitCycles"]), str(claim["openingCycles"])],
        capture_output=True, cwd=scratch / "src", env=env, timeout=30,
    )
    if result.returncode != expected:
        raise AssertionError(
            f"fastcheck {case}: expected exit {expected}, got {result.returncode}, "
            f"{result.stdout!r}, {result.stderr!r}"
        )
    if expected == 0 and not any(line.startswith(b"fastcheck-ok") for line in result.stdout.splitlines()):
        raise AssertionError(f"fastcheck {case}: missing fastcheck-ok marker: {result.stdout!r}")


def check_score(root, raw_claim, programs, case, exported, expected, over_limit_by=0):
    submission = root / "submission"
    output = root / "output"
    with submission.open("wb") as stream:
        write_prefix(stream, raw_claim, programs)
        stream.write(exported)
    current = contract.settings()
    overridden = {**current, "artifact": {**current["artifact"], "max_bytes": submission.stat().st_size - over_limit_by}}
    with patch.object(contract, "settings", return_value=overridden):
        code = score(submission, output)
    if code != 0:
        raise AssertionError(f"{case}: expected scorer exit 0, got {code}")
    result = json.loads((output / "result.json").read_text(encoding="utf-8"))
    if result not in expected:
        raise AssertionError(f"{case}: expected {expected!r}, got {result!r}")
    print(f"{case}: {result['status']} {result.get('reason', result.get('score'))}", flush=True)


def invalid(*reasons):
    return tuple({"status": "invalid", "reason": reason.value} for reason in reasons)


def run(root):
    claim = {"proofBytes": 3, "commitCycles": 5, "openingCycles": 7}
    raw_claim = json.dumps(claim).encode()
    programs = json.dumps({
        "schemaVersion": 1,
        "sizes": dict.fromkeys(SIZE_FIELDS, 1),
        "layout": dict.fromkeys(LAYOUT_FIELDS, 0),
        "steps": dict.fromkeys(PROGRAMS, 1),
        "images": dict.fromkeys(PROGRAMS, {"code": "13000000", "data": ""}),
    }).encode()
    (root / "output").mkdir()
    template = root / "template"
    prepare_template(template)
    settings = contract.settings()
    settings["limits"]["scorer"].update(timeout_seconds=20)
    with patch.object(contract, "TEMPLATE", template), patch.object(contract, "settings", return_value=settings):
        scratch = root / "trusted"
        challenge, env = compile_challenge(scratch, parse_artifact(programs), claim)
        targets = contract.targets()
        statement = "CommitGolf.Certificate submission {proofBytes} {commitCycles} {openingCycles}".format(**claim)
        theorem = f"\ntheorem certificate : {statement} := "
        different_claim = claim | {"proofBytes": claim["proofBytes"] + 1}
        different_statement = "CommitGolf.Certificate submission {proofBytes} {commitCycles} {openingCycles}".format(
            **different_claim)
        valid_source = SOLUTION + theorem + "⟨True.intro⟩\n"
        valid = export_solution(scratch, env, targets, "valid", valid_source)
        check_verifier(challenge, env, "valid", valid, 0)
        check_fastcheck(scratch, env, claim, "valid", valid_source, 0)
        check_score(root, raw_claim, programs, "valid", valid, ({
            "status": "evaluated", "score": 36, "metrics": {**claim, "proverCycles": 12},
        },))

        for case, source, exit_code, reason in (
            ("statement", SOLUTION + f"\ntheorem certificate : {different_statement} := ⟨True.intro⟩\n",
             11, Reason.STATEMENT_MISMATCH),
            ("axiom", SOLUTION + f"\naxiom assumedCertificate : {statement}\n" + theorem + "assumedCertificate\n",
             12, Reason.AXIOM_NOT_PERMITTED),
            ("sorry", SOLUTION + theorem + "sorry\n", 12, Reason.AXIOM_NOT_PERMITTED),
            ("kernel", "import Lean\n" + SOLUTION + INVALID_KERNEL_PROOF.format(statement=statement),
             13, Reason.KERNEL_REJECTED),
        ):
            exported = export_solution(scratch, env, targets, case, source)
            check_verifier(challenge, env, case, exported, exit_code)
            if case != "kernel":
                check_fastcheck(scratch, env, claim, case, source, exit_code)
            check_score(root, raw_claim, programs, case, exported, invalid(reason))

        metadata, _, _ = valid.partition(b"\n")
        check_score(root, raw_claim, programs, "truncated", valid[:-3], invalid(Reason.EXPORT_MALFORMED))
        for case, record in (
            ("exponent", b'{"ie":1e99999999999}'),
            ("nesting", b'{"ie":' + b"[" * 100_000 + b"0" + b"]" * 100_000 + b"}"),
        ):
            check_score(root, raw_claim, programs, case, metadata + b"\n" + record + b"\n",
                        invalid(Reason.EXPORT_MALFORMED, Reason.VERIFIER_LIMIT))
        check_score(root, raw_claim, programs, "oversize", valid, invalid(Reason.ARTIFACT_TOO_LARGE),
                    over_limit_by=1)


if __name__ == "__main__":
    for tool in ("lean", "lean4export", "commit-golf-verify", "commit-golf-fastcheck"):
        if shutil.which(tool) is None:
            raise SystemExit(f"Missing pinned executable on PATH: {tool}")
    with TemporaryDirectory(prefix="commit-golf-wrapper-") as directory:
        run(Path(directory))
