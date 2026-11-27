import json
from pathlib import Path
import shutil

import problem
import problem_check
from .kissing_timing import WORKLOADS


SOURCE = problem.ROOT / "problems/kissing-number-11"
TIMING_GATE = 1.0
ANGLE_VIOLATION = {"status": "invalid", "reason": "angle_below_minimum"}


def prove(verify, arch, entry):
    def evaluated(points):
        return {"status": "evaluated", "score": entry["display_rule"]["offset"] - points,
                "metrics": {entry["native_value"]: points}}

    sign_test = "    if a >= 0:"
    dot_limit = "DOT_LIMIT = UNIT_SCALE**2 // 2"
    faults = (
        ("kissing-rounded-boundary", sign_test,
         "    if a >= 0 > b:\n        return a + b * 2.0**0.5 > 0\n" + sign_test,
         {"rounded-violation": evaluated(2), "positive-real-valid": ANGLE_VIOLATION},
         "Rounding reversed both near-boundary grades for a nonnegative real term."),
        ("kissing-sign-branch", sign_test,
         "    if a < 0 < b:\n        return a + b * 2.0**0.5 > 0\n" + sign_test,
         {"negative-real-violation": evaluated(2), "negative-real-valid": ANGLE_VIOLATION},
         "Rounding reversed both near-boundary grades for a negative real term."),
        ("kissing-fixed-point-band", dot_limit, "DOT_ERROR //= 4\n" + dot_limit,
         {"narrow-band-violation": evaluated(2), "alphaevolve-594": ANGLE_VIOLATION},
         "Quartering the error band accepted the narrow-band violation and rejected the 594-point record."),
    )
    for name, original, mutation, expected, reason in faults:
        source = verify.scratch / name
        shutil.copytree(SOURCE, source)
        scorer = source / "score.py"
        text = scorer.read_text()
        if text.count(original) != 1:
            raise ValueError(f"{name} must replace exactly one scorer expression.")
        scorer.write_text(text.replace(original, mutation))

        report = verify.check(f"fault-{name}", source, target=arch, expected_exit=1)
        failures = {case["name"]: case["attempts"] for case in report["checks"] if not case["passed"]}
        verify.proof(name, report["failure_kind"] == "expectation_mismatch"
                     and report["repeatability"]["passed"]
                     and failures == {fixture: [grade, grade] for fixture, grade in expected.items()},
                     reason)


def measure(engine, evaluator, scratch, name, policy, native_value, machine_names):
    with problem_check.docker_scratch(f"{name}-", lambda: engine, dir=scratch) as root:
        candidate, working, output = (problem.writable(root / name) for name in ("candidate", "work", "output"))
        mounts = [
            (Path(__file__).with_name("kissing_timing.py"), "/measure.py", False),
            (SOURCE / "tests/alphaevolve-594/points.json", "/record.json", False),
            (candidate, "/candidate", True), (working, "/work", True),
            (working, "/input", False), (output, "/output", True),
        ]
        limits = engine.env["limits"]
        if limits["harness"]["cpus"] != limits["scorer"]["cpus"] or limits["scorer"]["cpus"] != 1:
            raise ValueError("The kissing timer requires a one-CPU harness and scorer.")
        arguments = json.dumps([name, policy, limits, native_value])
        status, log = engine.run(evaluator, ["python", "/measure.py", arguments],
                                 mounts, "/", user="20001:20001")
        if status != 0:
            raise ValueError(f"Kissing timing failed (exit {status}). {log[-1800:].strip()}")
        result = problem.json_read(output / "timing.json")
        if result["architecture"] not in machine_names:
            raise ValueError("The kissing timer must run natively.")
        return result


def time_grader(verify, arch, machine_names, entry, seed_slowdown):
    definition, checks, files = problem.validate(SOURCE)
    policy = definition["evaluator"]
    source = verify.scratch / "kissing-timing-source"
    problem.copy_files(files, source)
    timing = verify.evidence["kissing_number_timing"] = {"gate_seconds": TIMING_GATE, "workloads": {}}
    with verify.evaluator_engine("kissing-timing", SOURCE, timing, arch) as engine:
        evaluator = engine.build(source, checks["dockerfile"])
        limits = engine.env["limits"]
        timing.update(cpus=limits["harness"]["cpus"], evaluator_image=evaluator,
                      harness_timeout_seconds=limits["harness"]["timeout_seconds"],
                      scorer_timeout_seconds=limits["scorer"]["timeout_seconds"])

        for name in WORKLOADS:
            result = measure(engine, evaluator, verify.scratch, name, policy, entry["native_value"], machine_names)
            timing["workloads"][name] = result
            seconds = result["median_seconds"]
            if not 0 < seconds < TIMING_GATE:
                raise ValueError(f"Kissing {name} median {seconds:.3f}s is outside the (0, {TIMING_GATE:g}s) gate.")

        if seed_slowdown:
            delay = ["python", "-c", "import subprocess, sys, time; time.sleep(float(sys.argv[1])); "
                     "subprocess.run(sys.argv[2:], check=True)", str(TIMING_GATE), *policy["score"]]
            result = measure(engine, evaluator, verify.scratch, "radical_record", {**policy, "score": delay},
                             entry["native_value"], machine_names)
            timing["seeded_slowdown"] = result
            seconds = result["median_seconds"]
            verify.proof("kissing-timing", seconds >= TIMING_GATE,
                         f"The slowed grader completed with a {seconds:.3f}s median against a {TIMING_GATE:g}s gate.")
