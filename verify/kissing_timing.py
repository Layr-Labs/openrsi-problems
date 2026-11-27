from itertools import combinations, product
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
WORKLOADS = ("radical_record", "late_violation", "dense_radical_contacts", "exact_contacts")
COORDINATE_CAP = 2**79
NEAR_CONTACT_SCALE = 55_000


def radical_multiple(point, cap, step=0):
    factor = cap // max(map(abs, point)) - step
    if factor < 2:
        raise ValueError("A timing point needs two positive coprime multipliers.")
    return [[value * factor, value * (factor - 1)] for value in point]


def near_contacts(record):
    norms = [math.sumprod(point, point) for point in record]
    neighbours = [set() for _ in record]
    for i, j in combinations(range(len(record)), 2):
        dot = math.sumprod(record[i], record[j])
        if dot <= 0:
            continue
        twice_dot_squared = (2 * dot)**2
        norm_product = norms[i] * norms[j]
        if twice_dot_squared > norm_product:
            raise ValueError("The timing record violates the angle limit.")
        if twice_dot_squared * NEAR_CONTACT_SCALE**2 >= norm_product * (NEAR_CONTACT_SCALE - 1)**2:
            neighbours[i].add(j)
            neighbours[j].add(i)
    return neighbours


def exact_contact_record():
    axis = 10
    points = []
    lines = [(3 * row, 3 * row + 1, 3 * row + 2) for row in range(3)]
    lines += [tuple(3 * row + (start + slope * row) % 3 for row in range(3))
              for start, slope in product(range(3), repeat=2)]
    for line in lines:
        for signs in product((-1, 1), repeat=3):
            point = [0] * (axis + 1)
            point[axis] = 1
            for index, sign in zip(line, signs):
                point[index] = sign
            points.append(point)
    return points + [[0] * axis + [1]]


def workload(name, record, point_limit, native_value):
    if name not in WORKLOADS:
        raise ValueError(f"Unknown timing workload: {name}.")
    if name == "exact_contacts":
        record = exact_contact_record()
    if any(not any(point) or any(type(value) is not int for value in point) for point in record):
        raise ValueError("The timing record must contain nonzero integer points.")
    primitive = []
    for point in record:
        divisor = math.gcd(*point)
        primitive.append(tuple(value // divisor for value in point))
    contacts = near_contacts(primitive)
    directions = list(range(len(record)))
    expected = {"status": "invalid", "reason": "angle_below_minimum"}
    if name == "radical_record":
        expected = {"status": "evaluated", "score": point_limit - len(directions),
                    "metrics": {native_value: len(directions)}}
        points = [radical_multiple(point, COORDINATE_CAP) for point in primitive]
    else:
        busiest = max(directions, key=lambda i: len(contacts[i]))
        prefix = [i for i in directions if i != busiest and
                  (name != "dense_radical_contacts" or i in contacts[busiest])]
        tail = point_limit - len(prefix)
        if not contacts[busiest] or tail < 2:
            raise ValueError("The timing workload needs near contacts and room for a duplicate direction.")
        directions = prefix + [busiest] * tail
        points = [radical_multiple(primitive[i], COORDINATE_CAP) for i in prefix]
        points += [radical_multiple(primitive[busiest], COORDINATE_CAP, step) for step in range(tail)]

    comparisons = 0
    for i, j in combinations(directions, 2):
        comparisons += 1
        if i == j:
            break
    return points, expected, comparisons


def workload_evidence(raw, points):
    minimum_peak = COORDINATE_CAP
    for point in points:
        real, radical = zip(*point)
        coefficients = real + radical
        peak = max(map(abs, coefficients)) // math.gcd(*coefficients)
        if not any(radical) or peak <= COORDINATE_CAP // 2:
            raise ValueError("Each timing point must retain near-cap radical coefficients after normalization.")
        minimum_peak = min(minimum_peak, peak)
    sys.path.insert(0, "/opt/problem")
    try:
        grade = runpy.run_path("/opt/problem/score.py").get("grade")
    finally:
        sys.path.pop(0)
    angle_violation = grade.__globals__.get("angle_violation") if grade else None
    if not callable(angle_violation):
        return minimum_peak, None
    exact_tests = 0

    def count(*args, **kwargs):
        nonlocal exact_tests
        exact_tests += 1
        return angle_violation(*args, **kwargs)

    grade.__globals__["angle_violation"] = count
    try:
        grade(raw)
    finally:
        grade.__globals__["angle_violation"] = angle_violation
    return minimum_peak, exact_tests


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


def main(name, policy, limits, native_value, point_limit):
    record = json.loads(Path("/record.json").read_bytes())["points"]
    points, expected, comparisons = workload(name, record, point_limit, native_value)
    raw = json.dumps({"points": points}, separators=(",", ":")).encode()
    minimum_peak, exact_tests = workload_evidence(raw, points)
    CANDIDATE.write_bytes(raw)

    cgroup = Path("/sys/fs/cgroup")
    if (cgroup / "cpu.max").exists():
        quota_text, period = (cgroup / "cpu.max").read_text().split()
        quota, period = (0 if quota_text == "max" else int(quota_text)), int(period)
    else:
        cpu = cgroup / "cpu"
        quota, period = (int((cpu / name).read_text())
                         for name in ("cpu.cfs_quota_us", "cpu.cfs_period_us"))
    if quota != period or quota <= 0:
        raise ValueError("The timer requires a one-CPU cgroup quota.")
    EVIDENCE.write_text(json.dumps({
        "architecture": platform.machine(), "coordinate_cap": COORDINATE_CAP,
        "cpu_quota_us": quota, "cpu_period_us": period, "points": len(points), "bytes": len(raw),
        "minimum_normalized_peak_coefficient": minimum_peak, "comparisons": comparisons,
        "exact_tests": exact_tests,
        **measure(policy, limits, expected),
    }, allow_nan=False))


if __name__ == "__main__":
    main(*json.loads(sys.argv[1]))
