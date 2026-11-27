import json
from math import comb
from pathlib import Path
import platform
import sys
from time import perf_counter

sys.path.insert(0, "/opt/problem")
from score import COORDINATE_CAP, DIMENSION, UPPER_BOUND, grade


def measure():
    coefficients = [(COORDINATE_CAP, 1 - COORDINATE_CAP)] + [(COORDINATE_CAP, COORDINATE_CAP)] * (DIMENSION - 1)
    points = []
    for mask in range(UPPER_BOUND):
        signs = [-1 if mask & (1 << index) else 1 for index in range(DIMENSION)]
        point = [[sign * p, sign * q] for sign, (p, q) in zip(signs, coefficients)]
        point[0][1] += signs[0] * mask
        points.append(point)
    submission = Path("/output/points.json")
    submission.write_text(json.dumps({"points": points}, separators=(",", ":")), encoding="utf-8")
    comparisons = 0

    def scan_all(violations):
        nonlocal comparisons
        count = 0
        for comparisons, violation in enumerate(violations, 1):
            count += violation
        return count

    started = perf_counter()
    result = grade(submission.read_bytes(), scan_pairs=scan_all)
    elapsed = perf_counter() - started
    if comparisons != comb(UPPER_BOUND, 2) or result != {"status": "invalid", "reason": "distance_below_minimum"}:
        raise ValueError("The timing workload did not reach every distance comparison.")
    return {"architecture": platform.machine(), "points": len(points), "comparisons": comparisons,
            "coordinate_cap": COORDINATE_CAP, "seconds": elapsed, "result": result}


if __name__ == "__main__":
    print(json.dumps(measure()))
