import json
import math
from pathlib import Path
import sys

import problem
import problem_check
from .kissing_timing import WORKLOADS


SOURCE = problem.ROOT / "problems/kissing-number-11"
TIMING_GATE = 1.0
SLOWDOWN_SECONDS = 1.25
ANGLE_VIOLATION = {"status": "invalid", "reason": "angle_below_minimum"}


class TimingGateError(ValueError):
    pass


def check_timing(name, seconds):
    if not math.isfinite(seconds) or seconds <= 0:
        raise ValueError(f"Kissing {name} median {seconds:.3f}s must be finite and positive.")
    if seconds >= TIMING_GATE:
        raise TimingGateError(f"Kissing {name} median {seconds:.3f}s is outside the (0, {TIMING_GATE:g}s) gate.")


def prove(verify, arch, entry):
    def evaluated(points):
        return {"status": "evaluated", "score": entry["display_rule"]["offset"] - points,
                "metrics": {entry["native_value"]: points}}

    faults = (
        ("kissing-rounded-boundary", "a >= 0 > b",
         {"rounded-violation": evaluated(2), "positive-real-valid": ANGLE_VIOLATION},
         "Rounding reversed both near-boundary grades for a nonnegative real term."),
        ("kissing-sign-branch", "a < 0 < b",
         {"negative-real-violation": evaluated(2), "negative-real-valid": ANGLE_VIOLATION},
         "Rounding reversed both near-boundary grades for a negative real term."),
        ("kissing-fixed-point-band", None,
         {"half-band-violation": evaluated(2)},
         "Halving the error band failed the measured dot error test and accepted the half-band violation."),
    )
    for name, sign_test, expected, reason in faults:
        mutation = "original_score.DOT_ERROR //= 2\n" if sign_test is None else f"""
exact_positive = original_score.positive

def positive(a, b):
    if {sign_test}:
        return a + b * 2.0**0.5 > 0
    return exact_positive(a, b)

original_score.positive = positive
"""
        source = verify.fault_scorer(name, SOURCE, f"""import original_score
{mutation}
if __name__ == "__main__":
    original_score.main()
""")
        unit_failed = True
        if sign_test is None:
            code, log = verify.run(f"fault-{name}-unit", [sys.executable, "-c", """
import sys
import unittest

sys.path[:0] = [sys.argv[1], "tests"]
from score import original_score
from test_kissing_number import KissingNumberTests

test = KissingNumberTests("test_fixed_point_dot_error_stays_inside_band")
test.scorer = vars(original_score)
result = unittest.TextTestRunner().run(test)
sys.exit(not result.wasSuccessful())
""", source])
            unit_failed = code == 1 and "FAIL: test_fixed_point_dot_error_stays_inside_band" in log and (
                "The maximum fixed-point dot error needs a margin" in log)

        report = verify.check(f"fault-{name}", source, target=arch, expected_exit=1)
        failures = {case["name"]: case["attempts"] for case in report["checks"] if not case["passed"]}
        verify.proof(name, unit_failed and report["failure_kind"] == "expectation_mismatch"
                     and report["repeatability"]["passed"]
                     and failures == {fixture: [grade, grade] for fixture, grade in expected.items()},
                     reason)


def measure(engine, evaluator, scratch, name, policy, entry, machine_names):
    limits = engine.env["limits"]
    harness, scorer = limits["harness"], limits["scorer"]
    if harness["cpus"] != 1 or scorer["cpus"] != 1:
        raise ValueError("The kissing timer requires a one-CPU harness and scorer.")
    if harness["memory_mib"] != scorer["memory_mib"]:
        raise ValueError("The kissing timer requires equal harness and scorer memory limits.")
    with problem_check.docker_scratch(f"{name}-", lambda: engine, dir=scratch) as root:
        candidate, working, output = (problem.writable(root / stage) for stage in ("candidate", "work", "output"))
        mounts = [
            (Path(__file__).with_name("kissing_timing.py"), "/measure.py", False),
            (SOURCE / "tests/alphaevolve-594/points.json", "/record.json", False),
            (candidate, "/candidate", True), (working, "/work", True),
            (working, "/input", False), (output, "/output", True),
        ]
        arguments = json.dumps([name, policy, limits, entry["native_value"], entry["display_rule"]["offset"]])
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
                      memory_mib=limits["harness"]["memory_mib"],
                      harness_timeout_seconds=limits["harness"]["timeout_seconds"],
                      scorer_timeout_seconds=limits["scorer"]["timeout_seconds"])

        def run_workload(image, name, results, key):
            result = measure(engine, image, verify.scratch, name, policy, entry, machine_names)
            results[key] = result
            check_timing(key, result["median_seconds"])

        for name in WORKLOADS:
            run_workload(evaluator, name, timing["workloads"], name)

        if seed_slowdown:
            slow_source = verify.fault_scorer("kissing-slowdown", SOURCE, f"""from original_score import grade, main
from time import sleep

if __name__ == "__main__":
    sleep({SLOWDOWN_SECONDS})
    main()
""")
            slow_evaluator = engine.build(slow_source, checks["dockerfile"])
            try:
                run_workload(slow_evaluator, "radical_record", timing, "seeded_slowdown")
            except TimingGateError as error:
                verify.proof("kissing-timing", True, str(error))
            else:
                verify.proof("kissing-timing", False, "")
