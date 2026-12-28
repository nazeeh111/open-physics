"""Regression tests for strict chain inequalities and parameter binding."""
from copy import deepcopy
from fractions import Fraction
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from marker_orbit import CASES, batch, create, grid
from marker_orbit_check import check, read, pairs, constants, UNIT


class MarkerOrbitTests(unittest.TestCase):
    def setUp(self):
        self.four = create(*CASES[5])

    def test_certificates(self):
        for case in CASES:
            with self.subTest(name=case[0]):
                data = create(*case)
                result = check(data, case[0] == "chebyshev")
                self.assertEqual(result["density"], Fraction(case[2], case[1]))
                self.assertGreater(result["pack_slack"], 0)
                self.assertGreater(result["cover_slack"], 0)

    def test_parameter(self):
        with self.assertRaisesRegex(ValueError, "neighborhood"):
            check(self.four, True)
        self.four["lower"] = grid("2.6")
        with self.assertRaises(ValueError):
            check(self.four)
        pi0, pi1, e0, e1 = constants()
        self.assertLess(pi0, pi1)
        self.assertLess(e0, e1)
        self.assertGreater(e0*UNIT, 27182818284)
        self.assertLess(e1*UNIT, 27182818285)

    def test_strict_inequalities(self):
        for key in ["cover", "pack"]:
            for d in [-300, 300]:
                bad = deepcopy(self.four)
                bad[key][-1][1] += d
                with self.assertRaisesRegex(ValueError, "radius"):
                    check(bad)
        job = create(*CASES[6])
        job["advance"] = 5
        with self.assertRaisesRegex(ValueError, "step"):
            check(job)

    def test_inputs(self):
        for key in ["steps", "lower", "advance", "upper"]:
            with self.assertRaises(ValueError):
                check(dict(self.four, **{key: True}))
        with self.assertRaises(ValueError):
            check(dict(self.four, cover=self.four["cover"][:-1]))
        with self.assertRaises(ValueError):
            check(dict(self.four, pack=self.four["cover"]))
        with self.assertRaises(ValueError):
            pairs([("a", 1), ("a", 2)])

    def test_resume(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp)
            batch(p, True)
            old = (p / "chebyshev.json").read_bytes()
            self.assertEqual(check(read(p / "chebyshev.json"), True)["steps"], 372)
            batch(p, True)
            self.assertEqual(old, (p / "chebyshev.json").read_bytes())
            (p / "certified.csv").write_text("changed")
            with self.assertRaisesRegex(ValueError, "table"):
                batch(p, True)


if __name__ == "__main__":
    unittest.main()
