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
        entry, = catalog["packages"]
        definition = read_json(ROOT / "problems" / entry["id"] / "definition.json")
        self.assertEqual((entry["id"], entry["release"]), (definition["id"], definition["release"]))
        self.assertEqual((entry["unit"], entry["native_direction"]), ("points", "maximize"))
        self.assertEqual(entry["display_rule"]["operation"], "offset_minus_score")
        self.assertEqual(entry["display_rule"]["offset"], self.scorer.UPPER_BOUND)
        for case in self.checks["tests"]:
            with self.subTest(fixture=case["name"]):
                candidate = SOURCE / case["candidate"] / "points.json"
                result = self.scorer.grade(candidate.read_bytes())
                self.assertEqual({key: result[key] for key in case["expected"]}, case["expected"])
                if result["status"] == "evaluated":
                    native = entry["display_rule"]["offset"] - result["score"]
                    self.assertEqual(native, result["metrics"][entry["native_value"]])
                    self.assertEqual(native, len(read_json(candidate)["points"]))

    def test_rounded_angular_violation_is_rejected(self):
        cases = {case["name"]: case for case in self.checks["tests"]}
        candidate = SOURCE / cases["rounded-violation"]["candidate"] / "points.json"
        points = read_json(candidate)["points"]
        x, y = [[float(c[0]) + c[1] * 2.0**0.5 if isinstance(c, list) else float(c)
                 for c in point] for point in points]
        self.assertEqual(2 * sum(a * b for a, b in zip(x, y)), sum(a * a for a in x))
        self.assertEqual(self.scorer.grade(candidate.read_bytes()),
                         {"status": "invalid", "reason": "angle_below_minimum"})
