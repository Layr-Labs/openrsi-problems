from itertools import combinations
import json
from operator import add, mul
from pathlib import Path

try:
    from math import sumprod
except ImportError:
    def sumprod(left, right):
        return sum(map(mul, left, right))


DIMENSION = 11
UPPER_BOUND = 868
COORDINATE_CAP = 10**13
COEFFICIENT_DIGITS = len(str(COORDINATE_CAP))
MAX_SUBMISSION_BYTES = 512 * 1024


def invalid(reason):
    return {"status": "invalid", "reason": reason}


def reject_number(token):
    raise ValueError("Only integer literals are allowed")


def bounded_integer(token):
    if len(token.removeprefix("-")) > COEFFICIENT_DIGITS:
        raise ValueError("Integer exceeds the coefficient cap")
    return int(token)


def unique_object(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("Duplicate object key")
    return result


def coefficients(coordinate):
    if type(coordinate) is int:
        coordinate = [coordinate, 0]
    if (type(coordinate) is not list or len(coordinate) != 2
            or any(type(value) is not int or abs(value) > COORDINATE_CAP for value in coordinate)):
        raise ValueError("Invalid coordinate")
    return coordinate


def vector(point):
    if type(point) is not list or len(point) != DIMENSION:
        raise ValueError("Wrong dimension")
    p, q = zip(*map(coefficients, point))
    return p, q, tuple(map(add, p, q))


def positive(a, b):
    """Decide whether a + b√2 is positive."""
    if a >= 0:
        if b >= 0:
            return a > 0 or b > 0
        return a * a > 2 * b * b
    return b > 0 and 2 * b * b > a * a


def dot(x, y):
    p, q, combined_x = x
    r, s, combined_y = y
    pp = sumprod(p, r)
    qq = sumprod(q, s)
    mixed = sumprod(combined_x, combined_y) - pp - qq
    return pp + 2 * qq, mixed


def angular_violations(points, norm):
    norm_a, norm_b = norm
    for x, y in combinations(points, 2):
        a, b = dot(x, y)
        yield positive(2 * a - norm_a, 2 * b - norm_b)


def grade(raw, *, scan_pairs=any):
    if len(raw) > MAX_SUBMISSION_BYTES:
        return invalid("submission_too_large")
    try:
        payload = json.loads(raw.decode("utf-8"), parse_float=reject_number, parse_constant=reject_number,
                             parse_int=bounded_integer, object_pairs_hook=unique_object)
    except (ValueError, RecursionError):
        return invalid("invalid_json")
    if type(payload) is not dict or payload.keys() != {"points"}:
        return invalid("invalid_object")
    points = payload["points"]
    if type(points) is not list or not 1 <= len(points) <= UPPER_BOUND:
        return invalid("invalid_point_count")
    try:
        points = list(map(vector, points))
    except ValueError:
        return invalid("invalid_point")
    norm = dot(points[0], points[0])
    if norm == (0, 0):
        return invalid("zero_norm")
    if any(dot(point, point) != norm for point in points[1:]):
        return invalid("unequal_norms")
    if scan_pairs(angular_violations(points, norm)):
        return invalid("angle_below_minimum")
    return {"status": "evaluated", "score": UPPER_BOUND - len(points),
            "metrics": {"kissing_number": len(points)}}


if __name__ == "__main__":
    with Path("/input/submission").open("rb") as submission:
        result = grade(submission.read(MAX_SUBMISSION_BYTES + 1))
    Path("/output/result.json").write_text(json.dumps(result), encoding="utf-8")
