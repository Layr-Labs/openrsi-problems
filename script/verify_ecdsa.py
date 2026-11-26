"""Check whether the pinned ECDSA scorer selects different cases for equivalent circuits."""
import json
import os
from pathlib import Path
import re
import sys
import tempfile

import check_contract
import problem
import problem_check
from verify_problems import require

SOURCE = problem.ROOT / "problems/ecdsa.fail"
SCAFFOLD = SOURCE / "content/problem/scaffolds/ecdsa-point-add-sdk-v1/candidate/mod.rs"
FIRST_CASE = re.compile(r"CLASSICAL MISMATCH shot 0: .*? exp \((0x[0-9a-f]+),(0x[0-9a-f]+)\)")
SHOTS = re.compile(r"tested shots\s*:\s*(\d+)")


def main():
    image = os.environ.get("OPENRSI_ECDSA_IMAGE", "")
    try:
        require(re.fullmatch(r"sha256:[0-9a-f]{64}", image),
                "Set OPENRSI_ECDSA_IMAGE to the local prepared ARM64 evaluator image ID. See the verify skill.")
        info = json.loads(problem.docker("image", "inspect", image))[0]
        require((info["Id"], info["Os"], info["Architecture"]) == (image, "linux", "arm64"),
                "The cached ECDSA image must match its immutable ID and run on Linux ARM64.")
        root = problem.ROOT / ".verify/ecdsa"
        root.mkdir(parents=True, exist_ok=True)
        run = Path(tempfile.mkdtemp(dir=root))
        env = check_contract.environment(SOURCE, problem)
        env["limits"]["candidate"].update(memory_mib=2048, timeout_seconds=600)
        env["limits"]["scorer"].update(timeout_seconds=180)
        policy = problem.json_read(SOURCE / "definition.json")["evaluator"]
        first = SCAFFOLD.read_text()
        second = first.replace("let _registers", "let registers").replace(
            "    circuit.finish()", "    circuit.x(registers.target_x[0]);\n"
            "    circuit.x(registers.target_x[0]);\n    circuit.finish()")
        require(second != first, "The ECDSA starter changed. Update the equivalent fixtures.")
        cases = []
        runtime = problem_check.docker_runtime(problem, env, run)
        require(runtime["execution_mode"] == "native", "Run the ECDSA diagnostic on native ARM64.")
        evidence = {"image": image, "runtime": runtime, "cases": cases}
        engine = problem_check.DockerChecks(problem, env, run)
        try:
            with tempfile.TemporaryDirectory(dir=run) as temporary:
                scratch = Path(temporary)
                for label, circuit in (("identity", first), ("identity-repeat", first), ("identity-with-two-gates", second)):
                    candidate = scratch / label
                    candidate.mkdir()
                    (candidate / "mod.rs").write_text(circuit)
                    result = problem_check.score(problem, engine, image, policy, candidate, scratch / (label + "-run"), env)
                    logs = sorted(engine.logs.glob("*-scorer.log"))
                    error = f"{label} did not reach the scorer's first comparison. See {engine.logs}."
                    require(result.get("reason") == "trusted_evaluator_rejected" and logs, error)
                    log = logs[-1].read_text()
                    point, shots = FIRST_CASE.search(log), SHOTS.search(log)
                    require(point and shots, error)
                    cases.append({"candidate": label, "first_expected_point": point.groups(),
                                  "shots": int(shots[1]), "result": result})
            require(cases[0]["first_expected_point"] == cases[1]["first_expected_point"]
                    and cases[0]["shots"] == cases[1]["shots"], "The repeated identity run changed its cases.")
            evidence["candidate_dependent"] = cases[0]["first_expected_point"] != cases[2]["first_expected_point"]
        finally:
            engine.close()
            problem.write_json(run / "evidence.json", evidence)
        if evidence["candidate_dependent"]:
            print(f"KNOWN FAIL: equivalent circuits received different first expected points. {run / 'evidence.json'}")
            return 1
        print(f"INCONCLUSIVE: the first expected point matched. The scorer must expose all selected cases. {run}")
        return 2
    except (OSError, ValueError) as error:
        print(f"ECDSA verification error: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
