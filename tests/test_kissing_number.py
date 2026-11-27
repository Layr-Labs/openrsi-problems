from copy import deepcopy
from decimal import Decimal, localcontext
from itertools import combinations
import json
import math
from pathlib import Path
import random
import runpy
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "problems/kissing-number-11"
CATALOG = ROOT / "catalog/display-metadata.json"
sys.path.insert(0, str(ROOT / "script"))
import check_contract
import display_metadata
import problem


INVALID_REASONS = {
    "angle_below_minimum": {"angle-invalid-unequal", "duplicate-point", "negative-real-violation",
                            "rounded-violation", "narrow-band-violation", "odd-pell-duplicate",
                            "radical-first-violation", "integer-first-violation", "common-factor-violation",
                            "nonconsecutive-violation", "half-band-violation", "root-scale-violation"},
    "invalid_json": {"deep-nesting", "duplicate-key", "exponent-coordinate", "float-coordinate",
                     "infinity-token", "invalid-utf8", "malformed-json", "nan-token",
                     "negative-infinity-token", "overlong-integer"},
    "invalid_object": {"extra-key", "missing-key"},
    "invalid_point": {"boolean-coefficient", "boolean-coordinate", "coefficient-over-cap", "coordinate-over-cap",
                      "string-coordinate", "wrong-coefficient-count", "wrong-dimension"},
    "invalid_point_count": {"empty-points", "too-many-points"},
    "submission_too_large": {"oversized-answer"},
    "zero_norm": {"zero-vector", "zero-with-companion"},
}
ANSWER_FAILURES = {"missing-answer", "answer-directory"}


def sign_oracle(a, b):
    floor = math.isqrt(2 * b * b)
    if b > 0:
        return a + floor >= 0
    return a > floor


def exact_product(x, y):
    a, b = x
    c, d = y
    return a * c + 2 * b * d, a * d + b * c


def exact_inner(x, y):
    products = (exact_product(u, v) for u, v in zip(x, y))
    return tuple(map(sum, zip(*products)))


def exact_pair_passes(x, y):
    x, y = ([(c, 0) if type(c) is int else tuple(c) for c in point] for point in (x, y))
    dot = exact_inner(x, y)
    if not sign_oracle(*dot):
        return True
    left = exact_product((4, 0), exact_product(dot, dot))
    right = exact_product(exact_inner(x, x), exact_inner(y, y))
    return not sign_oracle(*(a - b for a, b in zip(left, right)))


class DisplayMetadataTests(unittest.TestCase):
    def test_catalog_matches_environment_unit(self):
        definition, _, _ = problem.validate(SOURCE)
        entry = display_metadata.load_catalog(CATALOG)[definition["id"], definition["release"]]
        env = check_contract.environment(SOURCE, problem)
        self.assertEqual(entry["unit"], env["score"]["unit"])
        self.assertEqual(entry["native_direction"], "maximize")
        self.assertEqual(entry["decimals"], 0)

    def test_catalog_rejects_invalid_schema(self):
        original = problem.json_read(CATALOG)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "catalog.json"
            for variant in (
                {"schema_version": True}, {"schema_version": 2}, {"packages": None}, {"extra": 1},
                {"packages": original["packages"] * 2},
            ):
                path.write_text(json.dumps({**original, **variant}))
                with self.subTest(catalog=variant), self.assertRaises(problem.CheckError):
                    display_metadata.load_catalog(path)

            for key, value in (
                ("extra", 1), ("decimals", True), ("decimals", 1.0), ("decimals", -1), ("decimals", 13),
                ("native_direction", "increase"), ("native_direction", "minimize"),
                ("unit", ""), ("unit", " "), ("unit", None), ("unit", "x" * 33),
                ("unit", "points\n"), ("unit", "po\u202eints"), ("unit", "<points>"), ("unit", "**points**"),
                ("unit", "widgets"), ("id", "INVALID"), ("release", True), ("native_value", "bad key"),
                ("id", "missing-problem"), ("release", "missing-release"), ("target_score", True),
                ("target_score", -1), ("target_score", original["packages"][0]["display_rule"]["offset"] + 1),
                ("display_rule", {"operation": "unknown", "offset": 868}),
                ("display_rule", {"operation": display_metadata.OFFSET_MINUS_SCORE}),
                ("display_rule", {"operation": display_metadata.OFFSET_MINUS_SCORE, "offset": True}),
                ("display_rule", {"operation": display_metadata.OFFSET_MINUS_SCORE, "offset": 868, "extra": 0}),
            ):
                document = deepcopy(original)
                document["packages"][0][key] = value
                path.write_text(json.dumps(document))
                with self.subTest(key=key, value=value), self.assertRaises(problem.CheckError):
                    display_metadata.load_catalog(path)

            document = deepcopy(original)
            entry = document["packages"][0]
            entry.update(decimals=12, target_score=(1 << 53) - 1)
            entry["display_rule"]["offset"] = (1 << 53) - 1
            path.write_text(json.dumps(document))
            self.assertTrue(display_metadata.load_catalog(path))

            entry["target_score"] = 1 << 53
            path.write_text(json.dumps(document))
            with self.assertRaisesRegex(problem.CheckError, "target_score"):
                display_metadata.load_catalog(path)

            del entry["target_score"]
            for offset in (-1, 1 << 53):
                entry["display_rule"]["offset"] = offset
                path.write_text(json.dumps(document))
                with self.subTest(offset=offset), self.assertRaisesRegex(problem.CheckError, "offset"):
                    display_metadata.load_catalog(path)
            entry["display_rule"]["offset"] = 0
            path.write_text(json.dumps(document))
            self.assertTrue(display_metadata.load_catalog(path))
            del entry["decimals"]
            path.write_text(json.dumps(document))
            with self.assertRaises(problem.CheckError):
                display_metadata.load_catalog(path)

            for raw in (
                '{"schema_version":1,"schema_version":1,"packages":[]}',
                '{"schema_version":1,"packages":[],"extra":NaN}',
                "[" * 12_000,
            ):
                path.write_text(raw)
                with self.subTest(raw=raw[:60]), self.assertRaises(problem.CheckError):
                    display_metadata.load_catalog(path)

    def test_entry_requires_integer_environment_score(self):
        entry = problem.json_read(CATALOG)["packages"][0]
        with tempfile.TemporaryDirectory() as directory:
            problems = Path(directory)
            folder = problems / entry["id"]
            folder.mkdir()
            definition = folder / "definition.json"
            definition.write_text("[]")
            with self.assertRaisesRegex(problem.CheckError, "Unknown display metadata release"):
                display_metadata.validate_entry(entry, problems)
            definition.write_bytes((SOURCE / "definition.json").read_bytes())
            path = folder / "environment.json"
            env = problem.json_read(SOURCE / "environment.json")
            for kind in ("number", "float"):
                env["score"]["kind"] = kind
                path.write_text(json.dumps(env))
                with self.subTest(kind=kind), self.assertRaisesRegex(problem.CheckError, "integer"):
                    display_metadata.validate_entry(entry, problems)
            env["score"].update(kind="integer", unit="Points (10 units) / unit + 2.50%")
            self.assertEqual(len(env["score"]["unit"]), 32)
            path.write_text(json.dumps(env))
            self.assertEqual(display_metadata.validate_entry({**entry, "unit": env["score"]["unit"]}, problems),
                             (entry["id"], entry["release"]))
            path.write_text("{")
            with self.assertRaises(problem.CheckError):
                display_metadata.validate_entry(entry, problems)
            with self.assertRaises(problem.CheckError):
                display_metadata.validate_entry({}, problems)
            with self.assertRaises(problem.CheckError):
                display_metadata.load_catalog(problems / "missing.json", problems)

    def test_display_requires_matching_integer_metric(self):
        definition = problem.json_read(SOURCE / "definition.json")
        entry = display_metadata.load_catalog(CATALOG)[definition["id"], definition["release"]]
        entry = {**entry, "native_value": "count"}
        score = entry["target_score"]
        native = display_metadata.display_value(entry["display_rule"], score)
        display_metadata.check_grade(entry, {"status": "evaluated", "score": score,
                                             "metrics": {entry["native_value"]: native}})
        display_metadata.check_grade(entry, {"status": "invalid"})
        for metrics in (None, {}, {entry["native_value"]: native + 1},
                        {entry["native_value"]: float(native)}, {entry["native_value"]: -1}):
            with self.subTest(metrics=metrics), self.assertRaises(problem.CheckError):
                display_metadata.check_grade(entry, {"status": "evaluated", "score": score, "metrics": metrics})
        offset = entry["display_rule"]["offset"]
        with self.assertRaisesRegex(problem.CheckError, "nonnegative"):
            display_metadata.check_grade(entry, {"status": "evaluated", "score": offset + 1,
                                                 "metrics": {entry["native_value"]: -1}})
        for invalid_score in (True, float(score), None):
            with self.subTest(score=invalid_score), self.assertRaisesRegex(problem.CheckError, "integer score"):
                display_metadata.display_value(entry["display_rule"], invalid_score)
        with self.assertRaisesRegex(problem.CheckError, "Unknown display rule operation"):
            display_metadata.display_value({"operation": "invalid"}, score)


class KissingTimingTests(unittest.TestCase):
    def test_gate_rejects_the_boundary_and_slower_medians(self):
        from verify.kissing import TimingGateError, check_timing

        check_timing("workload", 0.5)
        for seconds in (1.0, 1.25):
            with self.subTest(seconds=seconds), self.assertRaises(TimingGateError):
                check_timing("workload", seconds)
        for seconds in (0, -0.5, math.nan, math.inf, -math.inf):
            with self.subTest(seconds=seconds), self.assertRaisesRegex(ValueError, "finite and positive"):
                check_timing("workload", seconds)

    def test_timing_rejects_memory_mismatch_before_docker(self):
        from verify.kissing import measure

        engine = SimpleNamespace(env={"limits": {"harness": {"cpus": 1, "memory_mib": 512},
                                                "scorer": {"cpus": 1, "memory_mib": 64}}})
        with self.assertRaisesRegex(ValueError, "equal harness and scorer memory limits"):
            measure(engine, None, None, "radical_record", {}, {}, {"arm64"})


@unittest.skipUnless(hasattr(math, "sumprod"), "The problem evaluator uses Python 3.12+.")
class KissingNumberTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.scorer = runpy.run_path(str(SOURCE / "score.py"))
        cls.build = staticmethod(runpy.run_path(str(SOURCE / "build.py"))["build"])
        definition, cls.checks, _ = problem.validate(SOURCE)
        cls.entry = display_metadata.load_catalog(CATALOG)[definition["id"], definition["release"]]
        cls.env = check_contract.environment(SOURCE, problem)

    def test_every_fixture_has_the_expected_grade_and_reason(self):
        reasons = {name: reason for reason, names in INVALID_REASONS.items() for name in names}
        self.assertEqual({case["name"] for case in self.checks["tests"] if case["expected"]["status"] == "invalid"},
                         reasons.keys() | ANSWER_FAILURES)
        rule = self.entry["display_rule"]
        upper_bound = self.scorer["UPPER_BOUND"]
        self.assertEqual(display_metadata.display_value(rule, 0), upper_bound)
        self.assertIn(display_metadata.display_value(rule, self.entry["target_score"]), range(1, upper_bound + 1))
        self.assertEqual(self.scorer["MAX_SUBMISSION_BYTES"], self.env["artifact"]["max_bytes"])

        with tempfile.TemporaryDirectory() as directory:
            destination = Path(directory) / "submission"
            for case in self.checks["tests"]:
                name = case["name"]
                with self.subTest(fixture=name):
                    candidate = SOURCE / case["candidate"] / "points.json"
                    if name in ANSWER_FAILURES:
                        with self.assertRaises(SystemExit) as failure:
                            self.build(candidate, destination)
                        self.assertEqual(failure.exception.code, 1)
                        continue
                    self.build(candidate, destination)
                    raw = destination.read_bytes()
                    result = self.scorer["grade"](raw)
                    self.assertEqual({key: result.get(key) for key in case["expected"]}, case["expected"])
                    if name in reasons:
                        self.assertEqual(result.get("reason"), reasons[name])
                    else:
                        display_metadata.check_grade(self.entry, result)
                        self.assertEqual(display_metadata.display_value(rule, result["score"]),
                                         len(json.loads(raw)["points"]))

    def test_deep_nesting_reaches_the_recursion_guard(self):
        raw = (SOURCE / "tests/deep-nesting/points.json").read_bytes()
        with self.assertRaises(RecursionError):
            json.loads(raw)
        self.assertEqual(self.scorer["grade"](raw), {"status": "invalid", "reason": "invalid_json"})

    def test_oracle_decides_regression_fixtures(self):
        for name, expected in (
            ("rational-dot-valid", []),
            ("common-factor-violation", [(0, 1)]),
            ("nonconsecutive-violation", [(0, 2)]),
            ("half-band-violation", [(0, 1)]),
            ("root-scale-violation", [(0, 1)]),
        ):
            with self.subTest(fixture=name):
                points = json.loads((SOURCE / "tests" / name / "points.json").read_bytes())["points"]
                violations = [(i, j) for i, j in combinations(range(len(points)), 2)
                              if not exact_pair_passes(points[i], points[j])]
                self.assertEqual(violations, expected)

    def test_overlong_integer_without_interpreter_limit(self):
        candidate = SOURCE / "tests/overlong-integer/points.json"
        limit = sys.get_int_max_str_digits()
        try:
            sys.set_int_max_str_digits(0)
            self.assertEqual(self.scorer["grade"](candidate.read_bytes()),
                             {"status": "invalid", "reason": "invalid_json"})
        finally:
            sys.set_int_max_str_digits(limit)

    def test_scorer_entry_point_rejects_a_valid_submission_with_an_extra_byte(self):
        with tempfile.TemporaryDirectory() as directory:
            submission = Path(directory) / "submission"
            result = Path(directory) / "result.json"
            fixture = SOURCE / "tests/angle-boundary/points.json"
            raw = fixture.read_bytes()
            padded = raw.ljust(self.scorer["MAX_SUBMISSION_BYTES"])
            for padding, expected in (
                (b"", self.scorer["grade"](raw)),
                (b" ", {"status": "invalid", "reason": "submission_too_large"}),
            ):
                with self.subTest(extra_bytes=len(padding)):
                    submission.write_bytes(padded + padding)
                    paths = {"/input/submission": submission, "/output/result.json": result}
                    with patch("pathlib.Path", paths.__getitem__):
                        runpy.run_path(str(SOURCE / "score.py"), run_name="__main__")
                    self.assertEqual(json.loads(result.read_bytes()), expected)

    def test_point_cap_allows_angle_validation(self):
        dimension = self.scorer["DIMENSION"]
        point_cap = self.entry["display_rule"]["offset"]
        point = [1] + [0] * (dimension - 1)
        raw = json.dumps({"points": [point] * point_cap}).encode()
        self.assertEqual(self.scorer["grade"](raw), {"status": "invalid", "reason": "angle_below_minimum"})

    def test_fixed_point_dot_error_stays_inside_band(self):
        pairs = [[
            [1856134, 1689529, 1204902, 1239379, 1356961, 1053124, 1888963, 1090310, 1847598, 1765361, 1864861],
            [1776356, 1811415, 1005255, 1671604, 1614478, 1170037, 1698215, 1263988, 1544760, 1229033, 1413500],
        ], [
            [2, 1, 3, 2, 3, 2, 2, 3, 1, 2, 2],
            [1, 3, 1, 2, 2, 2, 2, 2, 3, 2, 3],
        ]]
        for name in ("angle-boundary", "half-band-violation", "root-scale-violation"):
            pairs.append(json.loads((SOURCE / "tests" / name / "points.json").read_bytes())["points"])

        scale = self.scorer["UNIT_SCALE"]
        fixed_point_unit = self.scorer["fixed_point_unit"]
        vector = self.scorer["vector"]
        with localcontext() as context:
            context.prec = 100
            root = Decimal(2).sqrt()

            def coordinates(point):
                return [Decimal(value) if type(value) is int else value[0] + value[1] * root for value in point]

            errors = []
            for x, y in pairs:
                left, right = coordinates(x), coordinates(y)
                norm_product = (math.sumprod(left, left) * math.sumprod(right, right)).sqrt()
                exact_dot = math.sumprod(left, right) / norm_product
                fixed_dot = math.sumprod(fixed_point_unit(vector(x)), fixed_point_unit(vector(y)))
                errors.append(abs(fixed_dot - exact_dot * scale**2) / scale)
            band = Decimal(self.scorer["DOT_ERROR"]) / scale
            self.assertLess(max(errors) + Decimal("0.25"), band,
                            "The maximum fixed-point dot error needs a margin of 0.25 fixed-point units.")

    def test_fixed_point_filter_matches_exact_angles(self):
        cap = self.scorer["COORDINATE_CAP"]
        dimension = self.scorer["DIMENSION"]
        random_source = random.Random(5018)
        points = [[random_source.randrange(-cap, cap + 1) for _ in range(dimension)]
                  for _ in range(12)]
        points += [[[random_source.choice((-cap, cap)), random_source.randrange(-cap, cap + 1)]
                    for _ in range(dimension)] for _ in range(24)]
        pairs = [(x, y) for index, x in enumerate(points) for y in points[index:]]
        for name in ("angle-boundary", "positive-real-valid", "negative-real-valid",
                     "rounded-valid", "rounded-violation", "negative-real-violation", "angle-valid-unequal",
                     "narrow-band-violation", "radical-first-violation"):
            pairs.append(json.loads((SOURCE / "tests" / name / "points.json").read_bytes())["points"])

        a, b = 1, 0
        pell_by_parity = {}
        while max(abs(a), abs(b)) <= cap:
            pell_by_parity[a < 0] = [a, b]
            a, b = 2 * b - a, a - b
        self.assertEqual(pell_by_parity.keys(), {False, True})
        for unit in pell_by_parity.values():
            pairs.extend((
                ([unit] + [0] * (dimension - 1), [1] + [0] * (dimension - 1)),
                ([unit, unit, 0] + [0] * (dimension - 3), [unit, 0, unit] + [0] * (dimension - 3)),
            ))

        vector = self.scorer["vector"]
        dot = self.scorer["dot"]
        grade = self.scorer["grade"]
        for x, y in pairs:
            left, right = vector(x), vector(y)
            self.assertEqual(dot(left, right), dot(right, left), (x, y))
            expected = "evaluated" if exact_pair_passes(x, y) else "invalid"
            for order in ([x, y], [y, x]):
                with self.subTest(points=order):
                    self.assertEqual(grade(json.dumps({"points": order}).encode())["status"], expected)

    def test_exact_sign_against_integer_square_root_oracle(self):
        random_source = random.Random(8327)
        pairs = [(a, b) for a in (-1, 0, 1) for b in (-1, 0, 1)]
        for bits in range(1, 401):
            a, b = (random_source.randrange(-(1 << bits), 1 << bits) for _ in range(2))
            pairs.extend(((a, b), (-a, b), (a, -b), (-a, -b)))
            boundary = math.isqrt(2 * b * b)
            pairs.extend((a, b) for a in (boundary - 1, boundary, boundary + 1,
                                         -boundary - 1, -boundary, -boundary + 1))
        pell = [(1, 0)]
        for _ in range(80):
            a, b = pell[-1]
            pell.append((a - 2 * b, b - a))
        pairs.extend((a * multiplier, b * multiplier) for a, b in pell
                     for multiplier in (-33, -5, -1, 1, 5, 33))

        rounded_differences = set()
        for a, b in pairs:
            with self.subTest(a=a, b=b):
                result = self.scorer["positive"](a, b)
                self.assertEqual(result, sign_oracle(a, b))
                if a * b < 0 and (a + b * 2.0**0.5 > 0) != result:
                    rounded_differences.add((a < 0, result))
        self.assertEqual(rounded_differences, {(True, True), (True, False), (False, True), (False, False)})
