"""Regression tests for two static means and a finite translated probe."""
from fractions import Fraction as Q
import json
from pathlib import Path
import unittest

from quantum_ruler import interval as iv, ising, mode
from quantum_ruler.contracts import analyze_input, verify_input

ROOT = Path(__file__).resolve().parents[1]
EIGHT, SIX = ising.SOURCE["fits"][2], ising.SOURCE["fits"][1]


class ReducedIntervals(unittest.TestCase):
    def test_published_cases(self):
        for name in ("mode", "interval"):
            d = json.loads((ROOT/"examples"/(name+".json")).read_text())
            a = json.loads((ROOT/"reports"/(name+".json")).read_text())
            verify_input(d, a)
            self.assertEqual(a["status"], "genuinely entangled")
            altered = dict(a, interval_sites=True)
            with self.assertRaises(ValueError):
                verify_input(d, altered)
            with self.assertRaises(ValueError):
                verify_input(dict(d, assumptions="changed"), a)

    def test_tight_support(self):
        a, b = iv.support(Q(".655"))
        self.assertLess(b-a, Q("1e-40"))
        self.assertTrue(Q("1.11050685433406534167") < a < b < Q("1.11050685433406534169"))
        t = iv.coefficients(Q(".655"), 3)
        self.assertGreater(t[-1], Q(".26"))
        self.assertLess(t[1], Q("-.34"))
        self.assertLess(t[2], Q("-.06"))

    def test_known_score(self):
        d = iv.example()
        r = analyze_input(d)
        self.assertEqual(r["compatibility"]["block"], 55039)
        self.assertEqual(r["proof"]["certified_through"], 224)
        self.assertGreater(Q(r["genuine_weight_lower"]), Q(".24138"))
        self.assertGreater(iv.weight(r["proof"], 224), 0)
        self.assertEqual(iv.weight(r["proof"], 225), 0)
        self.assertEqual(analyze_input(dict(d, xx_lower=".34874"))["status"], "open")
        self.assertEqual(analyze_input(dict(d, xx_lower=".4"))["status"], "incompatible")
        self.assertEqual(analyze_input(dict(d, xx_lower=".1"))["compatibility"]["block"], 1)
        self.assertEqual(analyze_input(dict(d, ensemble="uniform-origins"))["target"],
                         "mean over all interval origins")

    def test_finite_seam(self):
        d = dict(iv.example(), ensemble="finite-open", chain_sites=200)
        self.assertEqual(analyze_input(d)["status"], "open")
        self.assertEqual(analyze_input(dict(d, chain_sites=10000000))["status"], "genuinely entangled")
        # Two uncorrelated pairs cos(theta)|00> + sin(theta)|11>
        # have XX=0.4 when averaged over the three bonds, m=0.8.
        # These weaker simultaneous floors cannot certify GME.
        r = analyze_input(dict(d, chain_sites=4, interval_sites=4,
                               polarization_lower=".8", xx_lower=".4"))
        self.assertEqual(r["status"], "open")

    def test_reject(self):
        d = iv.example()
        for bad in (dict(ensemble="local"), dict(chain_sites=101), dict(polarization_lower=True),
                    dict(xx_lower="1.001"), dict(interval_sites=False), dict(test_ratio="1"),
                    dict(test_ratio=0), dict(ensemble="finite-open", chain_sites=20)):
            with self.assertRaises(ValueError):
                analyze_input(dict(d, **bad))
        with self.assertRaises(ValueError):
            iv.weight(analyze_input(d)["proof"], 15)

    def test_theorem_constants(self):
        low, high, _ = ising.ranges(EIGHT)
        # Every ratio in the full Figure 5 rounding envelope.
        a = iv.budget(low, high, Q("1e-6"), 32, 12)
        self.assertLess(Q(a["boundary_sum_upper"])+Q(a["tail_upper"]), Q(".48"))
        self.assertLess(Q(a["cost_per_interior_edge_upper"]), Q(".00006"))
        b = iv.budget(low, high, Q(0), 32, 12)
        self.assertIsNone(b["certified_through"])
        self.assertGreater(iv.weight(b, 10**15), Q(".58"))
        self.assertTrue(all(Q(i["upper"]) >= Q(j["upper"])
                            for i, j in zip(a["edge_bounds"], b["edge_bounds"], strict=True)))

    def test_analytic_edge_price(self):
        # p*mu <= sqrt(p(1-p))*sigma+(1-p)*h, equality at p=1/2.
        v = iv.Probe(Q(1), 1, iv.Error(Q(4), Q(0)), iv.Error(Q(3), Q(0)), iv.Error(Q(1), Q(0)))
        self.assertEqual(v.price(Q(0)), Q(1, 2))
        self.assertEqual(v._replace(sigma=iv.Error(Q(0), Q(0))).price(Q(0)), Q("0.2"))
        self.assertEqual(v._replace(excess=iv.Error(Q(0), Q(0))).price(Q(0)), 1)


class SingleProbe(unittest.TestCase):
    def test_hypothetical(self):
        r = analyze_input(mode.example())
        self.assertEqual(r["proof"]["certified_through"], 153)
        self.assertGreater(Q(r["genuine_weight_lower"]), Q(".143"))
        self.assertIn("conditional on the history used for calibration", r["target"])
        self.assertEqual(len(r["coefficients"]), 25)
        self.assertLess(Q(r["row_error_upper"]), Q(".000627"))
        self.assertGreater(Q(r["physical_floor"]), 0)
        self.assertGreaterEqual(Q(r["reference_upper"]), Q(r["physical_floor"]))

    def test_counts(self):
        x = mode.example()
        self.assertEqual(analyze_input(dict(x, misses=10**6))["status"], "open")
        v = analyze_input(dict(x, trials=10**10, misses=0, additive_miss_upper=0, radius=1))
        self.assertEqual(v["status"], "incompatible at stated risk")
        self.assertIsNone(v["genuine_weight_lower"])
        for bad in (dict(misses=True), dict(misses=-1), dict(trials=0), dict(detection_floor=0),
                    dict(predeclared=False), dict(bet_fraction=1), dict(log_risk="5"),
                    dict(misses=1000001), dict(radius=0)):
            with self.assertRaises(ValueError):
                analyze_input(dict(x, **bad))
        a = mode._log_penalty(Q(3, 4))
        self.assertTrue(Q("1.38629436111989061883") < a < Q("1.38629436111989061884"))


class TransverseIsing(unittest.TestCase):
    def test_boxes(self):
        lo, hi, g = ising.ranges(EIGHT)
        self.assertEqual(lo, Q(".655"))
        self.assertEqual(hi, Q(107, 163))
        self.assertEqual(g, Q("16.3"))
        self.assertEqual(ising.gap(lo, hi, g, Q(0)), (0, 0))
        for k in (1, 2, 4, 512):
            arr = ising._dyadic_cosines(k)
            self.assertEqual(arr[0], (ising.GRID,)*2)
            self.assertEqual(arr[-1], (-ising.GRID,)*2)
            self.assertTrue(all(r[0] >= s[1] for r, s in zip(arr, arr[1:])))
        with self.assertRaises(ValueError):
            ising._dyadic_cosines(6)

    def test_cold(self):
        r = ising.thermal(EIGHT, Q(".35"), 100000)
        self.assertEqual(r["status"], "genuinely entangled")
        self.assertGreater(Q(r["genuine_weight_lower"]), Q(".46"))
        self.assertGreater(r["through"], 480000)
        self.assertGreater(r["blocks_suffice"], r["through"])
        self.assertEqual(r["pair_test"]["at_one"], "entangled")
        self.assertEqual(r["pair_test"]["at_two"], "entangled")
        self.assertEqual(r["pair_test"]["from_three"], "separable")
        a, b, g = ising.ranges(EIGHT)
        m = ising.cold_margins(a, b, g, Q(".45"))
        self.assertGreater(Q(m[1][0]), Q(".00169"))
        self.assertLess(Q(m[2][1]), Q("-.1096"))

    def test_point_and_gap(self):
        r = ising.thermal(EIGHT, Q(".45"), 10000)
        self.assertGreater(Q(r["genuine_weight_lower"]), Q(".04"))
        self.assertTrue(Q(r["score_deficit"][1]) < Q(".00000015"))
        self.assertTrue(11000 < r["through"] < 12000)
        self.assertEqual(ising.thermal(EIGHT, Q(".45"), r["through"]+1)["status"], "open")
        self.assertLess(Q(r["pair_test"]["margins"][2][1]), Q("-.1"))
        self.assertGreater(Q(r["pair_test"]["margins"][1][0]), Q(".0016"))

    def test_warm(self):
        v = ising.thermal(EIGHT, Q(7), 100000)
        self.assertEqual(v["status"], "biseparable")
        self.assertEqual(v["pair_test"]["at_one"], "entangled")
        self.assertEqual(v["pair_test"]["at_two"], "separable")
        self.assertEqual(v["pair_test"]["from_three"], "separable")
        self.assertEqual(v["biseparable_from"], 83457)
        self.assertEqual(ising.thermal(EIGHT, Q(7), 83456)["status"], "open")
        self.assertEqual(ising.thermal(EIGHT, Q(8), 100000)["pair_test"]["at_one"], "separable")
        self.assertEqual(ising.thermal(SIX, Q(7), 100000)["pair_test"]["at_one"], "separable")
        self.assertEqual(ising.thermal(EIGHT, Q(21), 100000)["pair_test"]["at_one"], "separable")

    def test_separate_field_boxes(self):
        for fit, result in ((SIX, "separable"), (EIGHT, "entangled")):
            a, b, g = ising.ranges(fit)
            for t in (Q(1), Q("1.1")):
                u = ising.pair_test(a, b, g, t)
                self.assertEqual(u["at_two"], result)
                self.assertEqual(u["at_one"], "entangled")
                self.assertEqual(u["from_three"], "separable")

    def test_open_is_not_separable(self):
        a, b, g = ising.ranges(EIGHT)
        t = Q("7.455")
        self.assertEqual(ising.pair_test(a, b, g, t)["at_one"], "open")
        sides = {ising.pair_test(v, v, g, t)["at_one"] for v in (a, b)}
        self.assertEqual(sides, {"entangled", "separable"})
        self.assertEqual(ising.pair_test(a, b, g, Q("7.45"))["at_one"], "entangled")

    def test_checker_coverage(self):
        try:
            from tools.check_interval import audit_rows
        except ModuleNotFoundError as e:
            if e.name == "numpy":
                self.skipTest("numerical audit requires numpy")
            raise
        raw = json.loads((ROOT/"reports"/"atlas.json").read_text())["ising"]
        rows = raw["model_results"]
        audit_rows(raw)
        for bad in ([], rows[:-1], [rows[0]]+rows, [dict(rows[0], status="open")]+rows[1:],
                    [dict(rows[0], field_T="12")]+rows[1:]):
            with self.assertRaises(ArithmeticError):
                audit_rows(dict(raw, model_results=bad))

    def test_critical_and_malformed(self):
        with self.assertRaises(ValueError):
            ising.thermal(ising.SOURCE["fits"][0], Q(".45"), 64)
        with self.assertRaises(ValueError):
            ising.thermal(SIX, Q(".45"), 32)
        with self.assertRaises(ValueError):
            ising.thermal(EIGHT, Q(-1), 64)


if __name__ == "__main__":
    unittest.main()
