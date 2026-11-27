from itertools import combinations
import json
import math
from pathlib import Path
import platform
import runpy
from statistics import median
import subprocess
import sys
from time import perf_counter


CANDIDATE = Path("/candidate/points.json")
SUBMISSION = Path("/work/submission")
OUTPUT = Path("/output/result.json")
EVIDENCE = Path("/output/timing.json")
REPETITIONS = 5
WORKLOADS = ("radical_record", "late_violation", "dense_radical_contacts")


def radical_multiple(point, cap, step=0):
    factor = cap // max(map(abs, point)) - step
    if factor < 2:
        raise ValueError("A timing point needs two positive coprime multipliers.")
    return [[value * factor, value * (factor - 1)] for value in point]


def workload(name, record, scorer, native_value):
    if name not in WORKLOADS:
        raise ValueError(f"Unknown timing workload: {name}.")
    vector = scorer["vector"]
    normalized = [vector(point) for point in record]
    if any(q for _, q, _ in normalized):
        raise ValueError("The timing record must contain integer points.")
    cap, limit = scorer["COORDINATE_CAP"], scorer["UPPER_BOUND"]
    points = [radical_multiple(p, cap) for p, _, _ in normalized]
    if name == "radical_record":
        expected = {"status": "evaluated", "score": limit - len(points),
                    "metrics": {native_value: len(points)}}
        return points, expected, math.comb(len(points), 2), 1

    units = [scorer["fixed_point_unit"](vector(point)) for point in points]
    contacts = [[] for _ in points]
    lower, upper = (scorer["DOT_LIMIT"] - scorer["DOT_ERROR"],
                    scorer["DOT_LIMIT"] + scorer["DOT_ERROR"])
    for (i, left), (j, right) in combinations(enumerate(units), 2):
        if lower <= math.sumprod(left, right) <= upper:
            contacts[i].append(j)
            contacts[j].append(i)
    most_contacts = max(range(len(points)), key=lambda i: len(contacts[i]))
    neighbours = contacts[most_contacts]
    prefix = neighbours if name == "dense_radical_contacts" else [
        i for i in range(len(points)) if i != most_contacts
    ]
    tail = limit - len(prefix)
    if not neighbours or tail < 2:
        raise ValueError("The timing workload needs contacts and room for a duplicate direction.")
    p, _, _ = normalized[most_contacts]
    points = [points[i] for i in prefix] + [radical_multiple(p, cap, step) for step in range(tail)]
    comparisons = math.comb(len(prefix), 2) + len(prefix) * tail + 1
    return points, {"status": "invalid", "reason": "angle_below_minimum"}, comparisons, len(neighbours) * tail


def check_workload(raw, points, expected, minimum_exact, scorer):
    cap = scorer["COORDINATE_CAP"]
    vectors = [scorer["vector"](point) for point in points]
    minimum_peak = min(max(map(abs, p + q)) for p, q, _ in vectors)
    if not all(q for _, q, _ in vectors) or minimum_peak <= cap // 2:
        raise ValueError("Each timing point must retain near-cap radical coefficients after normalization.")

    grade = scorer["grade"]
    exact = scorer["angle_violation"]
    calls = 0

    def count(*args):
        nonlocal calls
        calls += 1
        return exact(*args)

    grade.__globals__["angle_violation"] = count
    try:
        if grade(raw) != expected or calls < minimum_exact:
            raise ValueError(f"The timing workload did not produce its grade and exact tests ({calls}).")
    finally:
        grade.__globals__["angle_violation"] = exact
    return minimum_peak, calls


def measure(policy, limits, expected):
    times = []
    for _ in range(REPETITIONS):
        SUBMISSION.unlink(missing_ok=True)
        OUTPUT.unlink(missing_ok=True)
        started = perf_counter()
        subprocess.run(policy["build"], check=True, cwd="/work", timeout=limits["candidate"]["timeout_seconds"])
        subprocess.run(policy["score"], check=True, cwd="/output", timeout=limits["scorer"]["timeout_seconds"])
        result = json.loads(OUTPUT.read_bytes())
        times.append(perf_counter() - started)
        if result != expected:
            raise ValueError(f"Unexpected timing-workload grade: {result}")
    return {"seconds": times, "median_seconds": median(times), "result": expected}


def main(name, policy, limits, native_value):
    scorer = runpy.run_path("/opt/problem/score.py")
    record = json.loads(Path("/record.json").read_bytes())["points"]
    points, expected, comparisons, minimum_exact = workload(name, record, scorer, native_value)
    raw = json.dumps({"points": points}, separators=(",", ":")).encode()
    minimum_peak, exact_tests = check_workload(raw, points, expected, minimum_exact, scorer)
    CANDIDATE.write_bytes(raw)

    cgroup = Path("/sys/fs/cgroup")
    if (cgroup / "cpu.max").exists():
        quota, period = map(int, (cgroup / "cpu.max").read_text().split())
    else:
        cpu = cgroup / "cpu"
        quota, period = (int((cpu / name).read_text())
                         for name in ("cpu.cfs_quota_us", "cpu.cfs_period_us"))
    if quota != period or quota <= 0:
        raise ValueError("The timer requires a one-CPU cgroup quota.")
    EVIDENCE.write_text(json.dumps({
        "architecture": platform.machine(), "coordinate_cap": scorer["COORDINATE_CAP"],
        "cpu_quota_us": quota, "cpu_period_us": period, "points": len(points), "bytes": len(raw),
        "minimum_normalized_peak_coefficient": minimum_peak, "comparisons": comparisons,
        "exact_tests": exact_tests, "radical_radical_exact_tests": exact_tests,
        **measure(policy, limits, expected),
    }, allow_nan=False))


if __name__ == "__main__":
    main(*json.loads(sys.argv[1]))
