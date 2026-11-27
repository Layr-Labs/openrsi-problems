from itertools import combinations
import json
from math import gcd, isqrt, sumprod
from operator import add
from pathlib import Path


DIMENSION = 11
UPPER_BOUND = 868
COORDINATE_CAP = 2**79
COEFFICIENT_DIGITS = len(str(COORDINATE_CAP))
MAX_SUBMISSION_BYTES = 512 * 1024

UNIT_SCALE = 1 << 20
COORDINATE_ERROR = DIMENSION * COORDINATE_CAP
# A nonzero coordinate has magnitude > 1/(3*cap), by multiplying by its conjugate.
ROOT_SCALE = 3 * COORDINATE_CAP * ((2 * COORDINATE_ERROR + 1) * UNIT_SCALE + COORDINATE_ERROR + 1)
SCALED_ROOT = isqrt(2 * ROOT_SCALE**2)
UNIT_ERROR = isqrt(DIMENSION) + 2
DOT_ERROR = UNIT_ERROR * (2 * UNIT_SCALE + UNIT_ERROR)
DOT_LIMIT = UNIT_SCALE**2 // 2


def invalid(reason):
    return {"status": "invalid", "reason": reason}


def reject_number(token):
    raise ValueError("Only integer literals are allowed")


def bounded_integer(token):
    if len(token.removeprefix("-")) > COEFFICIENT_DIGITS:
        raise ValueError("Integer exceeds the digit limit")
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
    divisor = gcd(*p, *q)
    if divisor > 1:
        p = tuple(value // divisor for value in p)
        q = tuple(value // divisor for value in q)
    if not any(q):
        return p, (), ()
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
    if not q:
        return pp, sumprod(p, s) if s else 0
    if not s:
        return pp, sumprod(q, r)
    qq = sumprod(q, s)
    mixed = sumprod(combined_x, combined_y) - pp - qq
    return pp + 2 * qq, mixed


def angle_violation(x, y, x_norm, y_norm):
    a, b = dot(x, y)
    if not positive(a, b):
        return False
    x_a, x_b = x_norm
    y_a, y_b = y_norm
    real = 4 * (a * a + 2 * b * b) - x_a * y_a
    if not (b or x_b or y_b):
        return real > 0
    radical = 8 * a * b - x_a * y_b - x_b * y_a
    return positive(real - 2 * x_b * y_b, radical)


def fixed_point_unit(point):
    p, q, _ = point
    if q:
        coordinates = tuple(a * ROOT_SCALE + b * SCALED_ROOT for a, b in zip(p, q))
    else:
        coordinates = tuple(a * ROOT_SCALE for a in p)
    length = isqrt(sumprod(coordinates, coordinates))
    # The floor norm is > (2*COORDINATE_ERROR+1)*UNIT_SCALE. Normalizing costs
    # < 1/UNIT_SCALE in L2, plus sqrt(DIMENSION)/UNIT_SCALE for flooring.
    return tuple(value * UNIT_SCALE // length for value in coordinates)


def grade(raw):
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
    norms = [dot(point, point) for point in points]
    if (0, 0) in norms:
        return invalid("zero_norm")
    prepared = zip(points, norms, map(fixed_point_unit, points))
    lower, upper = DOT_LIMIT - DOT_ERROR, DOT_LIMIT + DOT_ERROR
    for (x, x_norm, x_unit), (y, y_norm, y_unit) in combinations(prepared, 2):
        alignment = sumprod(x_unit, y_unit)
        if alignment < lower:
            continue
        if alignment > upper or angle_violation(x, y, x_norm, y_norm):
            return invalid("angle_below_minimum")
    return {"status": "evaluated", "score": UPPER_BOUND - len(points),
            "metrics": {"kissing_number": len(points)}}


def main():
    with Path("/input/submission").open("rb") as submission:
        result = grade(submission.read(MAX_SUBMISSION_BYTES + 1))
    Path("/output/result.json").write_text(json.dumps(result), encoding="utf-8")


if __name__ == "__main__":
    main()
