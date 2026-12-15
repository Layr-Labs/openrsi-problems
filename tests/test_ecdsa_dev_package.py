from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "script"))
import problem


class EcdsaDevPackageTests(unittest.TestCase):
    def test_checkout_matches_approved_source(self):
        folder = problem.ROOT / "packages/ecdsa.fail/package-dev-v1"
        definition, _, files = problem.validate(folder)
        self.assertEqual(definition["id"], "ecdsa.fail")
        self.assertEqual(definition["release"], folder.name)
        self.assertEqual(
            problem.digest(files),
            "dfcc2b2d327d836e11274eb984bcef48a426578e945f95e4b40464b56c0230f4",
        )
