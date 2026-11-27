import importlib.util
import json
from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "problems/kissing-number-11"


def read_json(path):
    return json.loads(path.read_bytes())


class KissingNumberTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        spec = importlib.util.spec_from_file_location("kissing_number_score", SOURCE / "score.py")
        cls.scorer = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.scorer)
        cls.checks = read_json(SOURCE / "checks.json")

    def test_catalog_display_recovers_each_evaluated_fixture(self):
        catalog = read_json(ROOT / "catalog/display-metadata.json")
        self.assertEqual(catalog["schema_version"], 1)
        for package in catalog["packages"]:
            with self.subTest(problem=package["id"], release=package["release"]):
                self.assertIn("decimals", package)
                self.assertIs(type(package["decimals"]), int)
                self.assertGreaterEqual(package["decimals"], 0)
        definition = read_json(SOURCE / "definition.json")
        entry, = (package for package in catalog["packages"]
                  if (package["id"], package["release"]) == (definition["id"], definition["release"]))
        self.assertEqual((entry["unit"], entry["native_direction"]), ("points", "maximize"))
        self.assertEqual(entry["decimals"], 0)
        self.assertEqual(entry["display_rule"]["operation"], "offset_minus_score")
        offset = entry["display_rule"]["offset"]
        self.assertEqual(offset, self.scorer.UPPER_BOUND)
        target = entry["target_score"]
        self.assertIs(type(target), int)
        self.assertGreaterEqual(target, 0)
        self.assertLess(target, offset)
        self.assertEqual(offset - target, 439)
        for case in self.checks["tests"]:
            with self.subTest(fixture=case["name"]):
                candidate = SOURCE / case["candidate"] / "points.json"
                result = self.scorer.grade(candidate.read_bytes())
                self.assertEqual({key: result[key] for key in case["expected"]}, case["expected"])
                if result["status"] == "evaluated":
                    native = offset - result["score"]
                    self.assertEqual(native, result["metrics"][entry["native_value"]])
                    self.assertEqual(native, len(read_json(candidate)["points"]))

    def test_grader_uses_the_global_maximum_norm(self):
        candidate = SOURCE / "tests/global-distance/points.json"
        self.assertEqual(self.scorer.grade(candidate.read_bytes()),
                         {"status": "invalid", "reason": "distance_below_minimum"})
        accepted = SOURCE / "tests/unequal-norms/points.json"
        self.assertEqual(self.scorer.grade(accepted.read_bytes()),
                         {"status": "evaluated", "score": 866, "metrics": {"kissing_number": 2}})

    def test_rounded_distance_violation_is_rejected(self):
        cases = {case["name"]: case for case in self.checks["tests"]}
        candidate = SOURCE / cases["rounded-violation"]["candidate"] / "points.json"
        points = read_json(candidate)["points"]
        x, y = [[float(c[0]) + c[1] * 2.0**0.5 if isinstance(c, list) else float(c)
                 for c in point] for point in points]
        self.assertEqual(sum((a - b)**2 for a, b in zip(x, y)),
                         max(sum(c*c for c in point) for point in (x, y)))
        self.assertEqual(self.scorer.grade(candidate.read_bytes()),
                         {"status": "invalid", "reason": "distance_below_minimum"})
