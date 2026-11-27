import json
from math import comb
from pathlib import Path
import platform
import runpy
from statistics import median
import subprocess
import sys
from time import perf_counter


CANDIDATE = Path("/candidate/points.json")
OUTPUT = Path("/output/result.json")
REPETITIONS = 5


def coefficients(point):
    for coordinate in point:
        if type(coordinate) is int:
            yield coordinate
        else:
            yield from coordinate


def scaled(point, factor, radical=0):
    result = []
    for coordinate in point:
        a, b = (coordinate, 0) if type(coordinate) is int else coordinate
        p, q = a * factor + 2 * b * radical, a * radical + b * factor
        result.append([p, q] if q else p)
    return result


def measure(points, expected, comparisons, policy):
    CANDIDATE.write_text(json.dumps({"points": points}, separators=(",", ":")), encoding="utf-8")
    times = []
    for _ in range(REPETITIONS):
        OUTPUT.unlink(missing_ok=True)
        started = perf_counter()
        subprocess.run(policy["build"], check=True)
        subprocess.run(policy["score"], check=True)
        result = json.loads(OUTPUT.read_bytes())
        times.append(perf_counter() - started)
        if result != expected:
            raise ValueError(f"Unexpected timing-workload grade: {result}")
    return {"points": len(points), "comparisons": comparisons, "seconds": times,
            "median_seconds": median(times), "result": result}


def main(workload, policy):
    constants = runpy.run_path("/opt/problem/score.py")
    cap = constants["COORDINATE_CAP"]
    limit = constants["UPPER_BOUND"]
    record = json.loads(Path("/record.json").read_bytes())["points"]
    scale = cap // max(abs(value) for point in record for value in coefficients(point))
    if workload == "scaled_record":
        points = [scaled(point, scale) for point in record]
        expected = {"status": "evaluated", "score": limit - len(record),
                    "metrics": {"kissing_number": len(record)}}
        comparisons = comb(len(record), 2)
    else:
        tail = limit - len(record)
        if scale <= tail + 1 or tail < 1:
            raise ValueError("Timing data needs a positive scale and room for a repeated direction.")
        points = [scaled(point, scale) for point in record]
        points.extend(scaled(record[-1], scale, scale - 2 - i) for i in range(tail))
        expected = {"status": "invalid", "reason": "angle_below_minimum"}
        comparisons = comb(limit, 2) - comb(tail + 1, 2) + 1
    cgroup = Path("/sys/fs/cgroup")
    if (cgroup / "cpu.max").exists():
        quota, period = map(int, (cgroup / "cpu.max").read_text().split())
    else:
        cpu = cgroup / "cpu"
        quota, period = (int((cpu / name).read_text())
                         for name in ("cpu.cfs_quota_us", "cpu.cfs_period_us"))
    if quota != period or quota <= 0:
        raise ValueError("The timer requires a one-CPU cgroup quota.")
    print(json.dumps({"architecture": platform.machine(), "coordinate_cap": cap,
                      "cpu_quota_us": quota, "cpu_period_us": period,
                      **measure(points, expected, comparisons, policy)}))


if __name__ == "__main__":
    main(sys.argv[1], json.loads(sys.argv[2]))
