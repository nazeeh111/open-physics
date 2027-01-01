from fractions import Fraction as Q
from pathlib import Path
import unittest

from quantum_ruler import column, revival, phase_pair, yb_dimer as yb
from quantum_ruler.contracts import analyze_input, verify_input
from quantum_ruler.dimer_bounds import I
from quantum_ruler.spectra import read_json

ROOT = Path(__file__).resolve().parents[1]


def ex(name):
    return read_json(ROOT/"examples"/(name+".json"))


class CompletionTests(unittest.TestCase):
    def test_four_certificates(self):
        for name in ("revival", "blocks", "axis", "phase-pair"):
            x = ex(name)
            out = read_json(ROOT/"reports"/(name+".json"))
            verify_input(x, out)
            with self.assertRaises(ValueError):
                verify_input(x, dict(out, kind="summary"))

    def test_scalar_and_matrix(self):
        x = ex("axis")
        r = column.report(x)
        self.assertFalse(r["cap_holds"])
        self.assertEqual(r["after_adding_cap_times_identity"]["shifted_minor_determinant"], "-19/10000")
        lo, hi = map(Q, r["maximum_negativity"])
        self.assertEqual(hi-lo, Q(1, 10**12))
        self.assertLess((Q(".15")+lo)**2, Q("11/400"))
        self.assertGreaterEqual((Q(".15")+hi)**2, Q("11/400"))
        self.assertTrue(column.report(dict(x, negativity_cap=".016"))["cap_holds"])

    def test_exact_nonbinary_boundary(self):
        x = dict(ex("axis"), correlations=[0, 0, "17/45"], negativity_cap=0)
        out = column.report(x)
        self.assertTrue(out["all_original_pairs_separable"])
        self.assertEqual(out["after_adding_cap_times_identity"]["method"], "positive tensor difference")
        y = dict(x, correlations=[0, 0, str(Q(17, 45)+Q(1, 10**19))])
        self.assertFalse(column.report(y)["cap_holds"])

    def test_conditional_pure_and_singular(self):
        x = dict(ex("axis"), remote=[0, 0, ".6"], measured=".6", eigenvalue_floor=0,
                 correlations=[0, 0, 1], negativity_cap=".4")
        self.assertEqual(column.report(x)["maximum_negativity"][1], "2/5")
        self.assertTrue(column.report(x)["cap_holds"])
        # A known first outcome can carry no coherence.
        out = column.report(dict(x, measured="1", correlations=x["remote"]))
        self.assertTrue(out["all_original_pairs_separable"])

    def test_complex_noncommuting_floor(self):
        x = ex("blocks")
        self.assertEqual(column.report(x)["after_addition"]["status"], "all separable")
        zero = [[0]*4 for _ in range(4)]
        y = dict(x, floor_block=zero)
        ans = column.report(y)["after_addition"]
        self.assertEqual(ans["method"], "rank one")
        self.assertLess(Q(ans["shifted_minor_determinant"]), 0)
        self.assertEqual(column.report(dict(y, added_block=x["floor_block"]))["after_addition"]["status"],
                         "all separable")

    def test_inconsistent(self):
        x = ex("axis")
        for bad in (dict(remote=[1, 1, 0]), dict(measured=1), dict(correlations=[0, 0, ".1"]),
                    dict(eigenvalue_floor=".11"), dict(negativity_cap="-.1"), dict(measured=True)):
            with self.assertRaises(ValueError):
                column.report(dict(x, **bad))
        for path, i, j, value in (("plus", 0, 0, ".1"), ("minus", 1, 0, ".2"),
                                   ("floor_block", 1, 1, ".2"), ("added_block", 3, 2, [0, 1])):
            data = ex("blocks")
            data[path][i][j] = value
            with self.assertRaises(ValueError):
                column.report(data)

    def test_proportional(self):
        x = ex("blocks")
        for d in (1, 2, 3):
            a = [["1/"+str(3*d) if i == j else 0 for i in range(d)] for j in range(d)]
            b = [[str(Q(v)*2) for v in row] for row in a]
            z = [[0]*d for _ in a]
            self.assertEqual(column.report(dict(x, plus=a, minus=b, floor_block=z, added_block=z))[
                "after_addition"]["status"], "all separable")


class RecoveryTests(unittest.TestCase):
    def test_cost(self):
        self.assertEqual(revival.cost(*map(Q, (".72", ".08", ".24", ".1"))), Q(7, 15))
        self.assertEqual(revival.cost(*map(Q, (".4", ".4", ".29", ".1"))), Q(".38"))
        self.assertEqual(revival.cost(*map(Q, (".25", ".25", ".1", ".1"))), 0)
        with self.assertRaises(ValueError):
            revival.cost(Q(".3"), Q(".01"), Q(".2"), Q(0))

    def test_matched_and_sampling(self):
        x = ex("revival")
        for v in ("0", ".05", ".25", ".99"):
            y = revival.report(dict(x, sampling_tv_upper=v))
            self.assertEqual(Q(y["loss_and_return_fraction_lower"]),
                             max(Q(".737478729546")-Q(v), Q(0)))
        for mode, expected in (("unspecified", "opposite endpoint signs only"),
                               ("continuous", "separable point"),
                               ("continuous-full-rank", "separable interval")):
            y = revival.report(dict(x, path=dict(x["path"], regularity=mode)))
            self.assertEqual(y["status"], expected)

    def test_bypass(self):
        x = ex("revival")
        y = dict(x, path=dict(x["path"], cross_norm_upper=".01"))
        v = revival.report(y)
        self.assertEqual(v["status"], "bounded negativity at reversal")
        self.assertEqual(v["loss_and_return_fraction_lower"], "0.000000000000")
        self.assertLessEqual(abs(Q(v["negativity_upper_at_YY_zero"])-Q(".005")), Q("1e-12"))

    def test_width_and_border(self):
        x = ex("revival")
        a = dict(diagonal_caps=[".05", ".45", ".45", ".05"], real_coherence_lower=".39")
        b = dict(diagonal_caps=[".45", ".05", ".05", ".45"], real_coherence_lower=".39")
        r = dict(x["path"], eigenvalue_floor=".05", cross_norm_upper=".06", yy_slope_per_T_upper=2)
        v = dict(x, start=a, end=b, path=r)
        y = revival.report(v)
        self.assertEqual(y["status"], "separable interval")
        self.assertEqual(Q(y["field_width_T_lower_per_matched_pair"]), Q(".08"))
        self.assertEqual(Q(y["matched_endpoint_fraction_lower"]), Q(".36"))
        self.assertEqual(revival.report(dict(v, path=dict(r, cross_norm_upper=".1")))["status"],
                         "separable point")
        # At the floor both opposite coherences are zero. A slope of
        # 0.5 allows only 1.45, while these endpoints require 1.56.
        for slope in (".2", ".5", "0.53793"):
            with self.assertRaises(ValueError):
                revival.report(dict(v, path=dict(r, yy_slope_per_T_upper=slope)))
        rev = dict(v, path=dict(r, yy_slope_per_T_upper="78/145"))
        self.assertEqual(revival.report(rev)["status"], "separable interval")
        with self.assertRaises(ValueError):
            revival.report(dict(v, sampling_tv_upper=".1", path=dict(r, yy_slope_per_T_upper=".5")))
        # The trace of the unselected block matters even with loose caps.
        loose = dict(diagonal_caps=[1]*4, real_coherence_lower=".49")
        with self.assertRaises(ValueError):
            revival.report(dict(x, start=loose, end=loose,
                                path=dict(x["path"], yy_slope_per_T_upper=".6")))
        with self.assertRaises(ValueError):
            revival.report(dict(v, path=dict(r, eigenvalue_floor=".06")))

    def test_exact_caps(self):
        x = ex("revival")
        a = dict(diagonal_caps=[0, ".5", ".5", 0], real_coherence_lower=".5")
        with self.assertRaises(ValueError):
            revival.report(dict(x, start=a))
        with self.assertRaises(ValueError):
            revival.endpoint(dict(a, diagonal_caps=[1, ".95", ".06", 1]), True)
        with self.assertRaises(ValueError):
            revival.endpoint(dict(a, diagonal_caps=[0, ".45", ".45", 0]), True)

    def test_phase_pair(self):
        x = ex("phase-pair")
        self.assertEqual(phase_pair.report(x)["sign"], "positive")
        self.assertEqual(phase_pair.report(dict(x, in_phase=["2.5", "2.7"], opposite_phase=["5", "6"]))[
            "sign"], "negative")
        y = dict(x, difference_nuisance=["-1", "2.226"])
        self.assertEqual(phase_pair.report(y)["sign"], "unresolved")
        with self.assertRaises(ValueError):
            phase_pair.report(dict(x, relative_gain=["0", "1"]))


class MaterialTests(unittest.TestCase):
    def test_constants(self):
        self.assertTrue(Q(".08617333") < yb.KB < Q(".08617334"))
        self.assertEqual(yb._gaps(), ["1.3859898614", "1.3859898615"])
        for x, y in [(1, "2.7182818284590452"), (-1, "0.3678794411714423")]:
            val = I(x).exp()
            self.assertTrue(Q(y) < val.lo <= val.hi < Q(y)+Q("1e-16"))
        with self.assertRaises(ValueError):
            I(1)/I(-1, 1)

    def test_study(self):
        for m, a, sign in [("1", "A", "separable"), ("2", "B", "separable"),
                           ("2", "A", "entangled"), ("1", "B", "entangled")]:
            val = yb.pair(Q("1.2"), Q("3.8"), m, a)
            self.assertEqual(val["status"], sign)
        self.assertEqual(yb.pair(Q(".4"), Q("2.13"))["status"], "separable")
        self.assertIn("crystal x=", yb.pair(Q(".4"), Q("2.13"))["pauli_frame"])
        self.assertEqual(yb.pair(Q(".4"), Q("2.13"), "2", "B")["status"], "entangled")
        self.assertEqual(yb.pair(Q("1.5"), Q(0))["status"], "separable")

    def test_crystal_frame(self):
        p = yb.pair(Q(".4"), Q(0))["pauli"]
        self.assertLess(Q(p["xx"][1]), Q("-.91"))
        self.assertGreater(Q(p["zz"][0]), Q(".91"))
        v = yb.point(*yb.assignment("1", "A"), Q(".4"), Q(0))
        for name, sign in (("odd_coherence", 1), ("even_coherence", -1)):
            # X = -z, Y = y and Z = x in the field frame.
            c = (I(*p["zz"])+I(*p["yy"])*sign)/4
            self.assertTrue(c.lo <= v[name].lo <= v[name].hi <= c.hi)

    def test_endpoints(self):
        a = yb.sensitivity()
        self.assertGreater(Q(a["warm"]["start"]["odd_bell_excess"]), Q(".0225"))
        self.assertGreater(Q(a["warm"]["inner"]["ppt_gap"]), Q(".00017"))
        self.assertGreater(Q(a["warm"]["stripe"]["ppt_gap"]), Q(".000019"))
        self.assertLess(Q(a["cool"]["endpoint_trace_distance_upper"]), Q(".0372"))
        self.assertGreater(Q(a["cool"]["end"]["even_bell_excess"]), Q(".048"))
        self.assertEqual(yb.example(), ex("revival"))
        vals = yb.phase_targets()["predictions"]
        self.assertGreater(Q(vals[0]["contrast"][0]), 2)
        self.assertLess(Q(vals[1]["contrast"][1]), -2)
        self.assertGreater(Q(analyze_input(yb.example(model="2"))["loss_and_return_fraction_lower"]),
                           Q(".7363"))

    def test_invalid(self):
        for t, b in ((Q(0), 1), (Q(1), -1), (Q(1), 10)):
            with self.assertRaises(ValueError):
                yb.pair(t, Q(b))


if __name__ == "__main__":
    unittest.main()
