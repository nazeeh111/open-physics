"""Branch limits, exact controls and strict input checks."""
from fractions import Fraction as Q
import json
from pathlib import Path
import unittest

from quantum_ruler import plateau as p, plateau_ring, shapes
from quantum_ruler.contracts import analyze_input, verify_input

ROOT = Path(__file__).resolve().parents[1]


class LadderMeasurements(unittest.TestCase):
    def test_replay(self):
        for name in ("shapes", "plateau"):
            d = json.loads((ROOT/"examples"/(name+".json")).read_text())
            r = json.loads((ROOT/"reports"/(name+".json")).read_text())
            verify_input(d, r)
            for change in (dict(status="verified"), dict(source="other"), dict(extra=False)):
                with self.assertRaises(ValueError):
                    verify_input(d, dict(r, **change))
            with self.assertRaises(ValueError):
                verify_input(dict(d, assumptions="replaced"), r)
            with self.assertRaises(ValueError):
                analyze_input(dict(d, extra="test"))

    def test_auxiliary_bounds(self):
        self.assertEqual([plateau_ring.verify_row(*row) for row in plateau_ring.SUPPORT],
                         [(924, i) for i in (36, 40, 40, 32, 44)])
        with self.assertRaises(ArithmeticError):
            plateau_ring._matrix(1, True)

    def test_uniform(self):
        get = lambda **change: analyze_input(dict(p.example(), **change))
        r = get()
        self.assertEqual(r["triplet_upper"], "0.3066113939")
        self.assertEqual(r["entangled_rung_fraction_lower"], "0.3867772122")
        self.assertEqual(get(magnetization_upper=".16026")["status"], "entangled rungs required")
        self.assertEqual(get(magnetization_upper=".16027")["status"], "open")
        self.assertEqual(get(other_width_upper_K="1.69283")["status"], "open")
        self.assertEqual(get(magnetization_upper="1")["status"], "open")
        self.assertGreater(Q(get(leg_transverse_lower_K=0)["entangled_rung_fraction_lower"]), Q(".0418"))
        self.assertEqual(get(reference_field_T="1")["triplet_upper"], "1.0000000000")

    def test_variable_labels(self):
        q = dict(p.example(), rung_energy="arbitrary-label-function", leg_transverse_lower_K=0,
                 other_width_upper_K=".1")
        r = analyze_input(q)
        self.assertEqual(r["entangled_rung_fraction_lower"], "0.0971913606")
        w = analyze_input(dict(q, other_width_upper_K=".5"))
        self.assertEqual(w["status"], "open")
        self.assertEqual(w["magnetization_strictly_below"], "0.0144700433")
        self.assertGreater(Q(analyze_input(dict(q, other_width_upper_K=".5", magnetization_upper=0))
                             ["entangled_rung_fraction_lower"]), Q(".04995"))
        self.assertEqual(analyze_input(dict(q, reference_field_T=".25"))["triplet_upper"], "1.0000000000")

    def test_zero_field(self):
        d = dict(p.example(), target="zero-field", target_temperature_upper_K=".5")
        self.assertGreater(Q(analyze_input(d)["entangled_rung_fraction_lower"]), Q(".215"))
        self.assertEqual(analyze_input(dict(d, target_temperature_upper_K="1"))["status"], "open")

    def test_limiting_cases(self):
        for flag in (False, True):
            # No horizontal exchange or thermal debit. The inequality reduces to t<=m.
            self.assertEqual(p.solve(1, Q(1, 8), 0, 0, 0, 0, flag)[:2], (Q(1, 8), Q(1, 2)))
            self.assertEqual(p.solve(1, Q(1, 2), 0, 0, 0, 0, flag)[0], Q(1, 2))
            self.assertEqual(p.solve(1, 0, 1, 0, 3, 1, flag)[0], 1)

    def test_input(self):
        cases = [dict(leg_norm_upper_K=".1"), dict(reference_temperature_upper_K="-1"),
                 dict(magnetization_upper=True), dict(g_lower=0), dict(reference_field_T=-1),
                 dict(rung_energy="arbitrary-label-function"), dict(source=" "),
                 dict(target_temperature_upper_K="1"), dict(target="zero-field"),
                 dict(leg_transverse_lower_K="-1"), dict(other_width_upper_K="-1")]
        for x in cases:
            with self.assertRaises(ValueError, msg=repr(x)):
                analyze_input(dict(p.example(), **x))

    def test_momentum_grid(self):
        from math import pi, cos
        for n in (2, 4, 6, 8, 10, 14, 16, 98, 100, 102):
            x = [cos(2*pi*i/n) for i in range(n)]
            self.assertGreaterEqual(float(shapes.kernel(n))+1e-14, sum(max(0, -a)*(1-a) for a in x)/n)
        # Two spins on each independent periodic leg, each bond counted
        # twice. The only active mode at pi connects a singlet to a
        # triplet with gap 2J. The bulk kernel would give a false positive.
        d = dict(shapes.example(), even_low_to_retained_upper=0, odd_low_to_retained_upper=0,
                 relative_moment_allowance=0, leg_exchange_upper_meV=1, periodic_rungs=2)
        self.assertEqual(analyze_input(d)["status"], "open")
        self.assertEqual(shapes.kernel(2), 1)
        for v in [1, True, 3, "6", 0]:
            with self.assertRaises(ValueError):
                analyze_input(dict(d, periodic_rungs=v))
        del d["periodic_rungs"]
        with self.assertRaises(ValueError):
            analyze_input(d)
        with self.assertRaises(ValueError):
            analyze_input(dict(p.example(), geometry="finite"))

    def test_shape_bound(self):
        d = shapes.example()
        r = analyze_input(d)
        self.assertEqual(r["status"], "independent legs excluded")
        self.assertGreater(Q(r["even_energy_after_error_lower_meV"]), Q("1.7126"))
        self.assertLess(Q(r["leg_ceiling_upper_meV"]), Q("1.6907"))
        for a in (dict(temperature_upper_K="1.5"), dict(even_low_to_retained_upper=".04342"),
                  dict(odd_low_to_retained_upper=".05"), dict(relative_moment_allowance=".04"),
                  dict(odd_edge_meV="1e-12")):
            self.assertEqual(analyze_input(dict(d, **a))["status"], "open")
        self.assertEqual(analyze_input(dict(d, even_low_to_retained_upper=".04341"))["status"],
                         "independent legs excluded")
        for a in (dict(even_retained_positive=1), dict(temperature_upper_K=0),
                  dict(relative_moment_allowance=1), dict(even_edge_meV=0),
                  dict(odd_low_to_retained_upper="-1")):
            with self.assertRaises(ValueError):
                analyze_input(dict(d, **a))


if __name__ == "__main__":
    unittest.main()
