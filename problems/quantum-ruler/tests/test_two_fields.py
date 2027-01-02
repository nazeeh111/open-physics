"""Regression and failure controls for the field comparison in Section 5."""
from fractions import Fraction as Q
from math import exp
import unittest

from tools import two_fields as f


class TwoFields(unittest.TestCase):
    def test_published_inequalities(self):
        report = f.read_json(f.HERE.parent/"reports"/"two-fields.json")
        for case, out in (("ideal", f.ground()), ("finite", f.thermal())):
            for key, value in out.items():
                self.assertEqual(report[case][key], value)
            self.assertTrue(all(Q(g) > 0 for g in out["gap_floors"]))
        self.assertEqual(Q(f.ground()["entangled_rung_fraction_lower"]), Q(".6886"))
        self.assertGreater(Q(f.thermal()["decrease_bits_lower"]), Q(".0436"))
        self.assertGreater(Q(report["critical_fields"]["endpoint_box_ratio_floor"]), Q(".481"))

    def test_controls(self):
        for obj in (f.ground(".48"), f.thermal(D=".5"), f.thermal(M=".8"),
                    f.thermal(m=".35"), f.thermal(T="2")):
            self.assertEqual(obj["status"], "open")
            self.assertNotIn("decrease_bits_lower", obj)
        for kwargs in (dict(H=6), dict(M="1.01"), dict(D="-.1"), dict(g=0), dict(m="-.1")):
            with self.assertRaises(ValueError):
                f.thermal(**kwargs)
        for p in ("0", "1.001"):
            with self.assertRaises(ValueError):
                f.ground(p)

    def test_incompatible_certificate(self):
        r = f.read_json(f.HERE/"field_trials.json")[0]
        r["emitters"][0][0][0][0] = 2*r["scale"]
        with self.assertRaises(ValueError):
            list(f.certify(r))

    def test_nonempty_design_and_rewiring(self):
        # A product of thermal dimers, J=0, R=12 K, with g=2.
        # Moving all dimers to the legs preserves both magnetizations.
        def magnet(b):
            h = 2*.671714*b
            return (1-exp(-2*h/.12))/(1+exp((12-h)/.12)+exp(-h/.12)+exp(-2*h/.12))
        self.assertLess(magnet(6.4), .03)
        self.assertGreater(magnet(14.1), .94)

    def test_entropy_endpoints(self):
        self.assertEqual(f.entropy(Q(0)), 0)
        self.assertEqual(f.entropy(Q(1)), 0)
        self.assertEqual(Q(f.bounds(Q(0), Q(1))["decrease_bits_lower"]), 1)
        self.assertEqual(Q(f.bounds(Q(".7"), Q(1))["low_relative_entropy_bits_lower"]), 0)
