"""Small regression and falsification tests for the coefficient calculator."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import unittest

HERE = Path(__file__).resolve().parent
tool = run_path(str(HERE / "__main__.py"))
lin, price, red = (tool[k] for k in ("lin", "price", "red"))
examples, result = tool["EXAMPLES"], tool["result"]
modes = ("fixed", "free")


def block(a, b):
    n = len(a)
    if n != len(b):
        raise ValueError("block sizes must agree")
    return [x+[0]*n for x in a]+[[0]*n+x for x in b]


def to_json(a):
    n = len(a)//2
    return [[[str(a[i][j]), str(a[i+n][j])] for j in range(n)] for i in range(n)]


def together(left, right):
    h, g = (lin["read_angles"](examples[k]) for k in (left, right))
    # Form a direct sum, then mix its two coordinate copies by a
    # rational orthogonal transformation so the decomposition is hidden.
    s, t = Q(3, 5), Q(4, 5)
    eye = lin["eye"](2)
    u = [x+y for x, y in zip(lin["scale"](eye, s), lin["scale"](eye, t))]
    u += [x+y for x, y in zip(lin["scale"](eye, -t), lin["scale"](eye, s))]
    u = block(u, u)
    data = []
    for a, b in zip(h, g):
        z = lin["matrix"](block(to_json(a), to_json(b)))
        data.append(to_json(lin["prod"](u, lin["prod"](z, lin["transpose"](u)))))
    return data


class Coefficients(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.same = result(examples["same"])
        cls.cross = result(examples["cross"])
        cls.unused = result(examples["unused"])

    def test_single_edge(self):
        for mode in modes:
            ans = self.same[mode]
            self.assertEqual(ans["coefficient"], ["0.1024167738783789", "0.1024167738783790"])
            self.assertTrue(ans["omission_is_exact"])
            self.assertEqual(ans["coefficient"], ans["omitting_unused_constraint"])
            u = red["F"](-8838, -963, 513)/(16*lin["base"]["DSTAR"])
            self.assertEqual(ans["relaxed_in_cubic_field"], red["encode"](u))

    def test_adjustable_gate(self):
        self.assertEqual(self.cross["fixed"]["coefficient"][0], "0.1036972856690413")
        self.assertEqual(self.cross["free"]["coefficient"][0], "0.0945795102830124")
        for mode in modes:
            self.assertTrue(self.cross[mode]["omission_is_exact"])

    def test_nonnormal(self):
        for mode, charge in zip(modes, ["0.0000866299628542", "0.0003848657021132"]):
            out = self.unused[mode]
            self.assertEqual(out["calculation"], "orthogonal ranges")
            self.assertEqual(out["unused_cost"][0], charge)
            self.assertFalse(out["omission_is_exact"])
            self.assertLess(Q(out["omitting_unused_constraint"][1]), Q(out["coefficient"][0]))

    def test_ordinary_saddle(self):
        data = examples["three"]
        direct = result(data, 0)
        tested = result(data)
        for mode in modes:
            u, v = map(Q, tested[mode]["coefficient"])
            lo, hi = map(Q, direct[mode]["coefficient"])
            self.assertLessEqual(lo, u)
            self.assertLessEqual(v, hi)
            self.assertLess(v-u, Q(1, 10**10))
            self.assertFalse(tested[mode]["omission_is_exact"])
            self.assertEqual(tested[mode]["calculation"], "certified saddle bounds")

    def test_distinct_summands(self):
        out = result(together("same", "cross"))
        self.assertEqual(out["commutant_dimension"], 2)
        self.assertEqual(out["fixed"]["coefficient"], self.same["fixed"]["coefficient"])
        self.assertEqual(out["free"]["coefficient"], self.cross["free"]["coefficient"])

    def test_identical_summands(self):
        out = result(together("unused", "unused"))
        self.assertEqual(out["commutant_dimension"], 4)
        for mode in modes:
            self.assertEqual(out[mode]["coefficient"], self.unused[mode]["coefficient"])

    def test_commuting_summand(self):
        data = [[[0, 1, 0], [1, 0, 0], [0, 0, 5]],
                None, None, [[1, 0, 0], [0, -1, 0], [0, 0, 3]],
                [[0, [0, -1], 0], [[0, 1], 0, 0], [0, 0, 1]]]
        out = result(data)
        self.assertEqual(out["status"], "reducible")
        for mode in modes:
            self.assertEqual(list(map(Q, out[mode]["coefficient"])), [0, 0])

    def test_commuting(self):
        for data in ([None]*5, ["Z", "Z", None, "Z", None]):
            self.assertEqual(result(data)["status"], "commuting")

    def test_exact_entries(self):
        for data in ([], [[[0.5]]]+[None]*4, [[[True]]]+[None]*4,
                     [[[1, 2], [3, 1]]]+[None]*4, ["X", [[0]]]+[None]*3):
            with self.assertRaises((ValueError, ArithmeticError)):
                result(data)

    def test_reject_wrong_multiplier(self):
        identity = lin["eye"](1)
        with self.assertRaises(ArithmeticError):
            price["at_multiplier"](identity, identity, (Q(2), Q(3)),
                                   (Q(1, 2), Q(3, 4)), identity)

    def test_reject_data_corruption(self):
        # Use a wrong in-memory object. No temporary coefficient files.
        class BadData:
            @staticmethod
            def read_bytes():
                return b""
        with self.assertRaises(ArithmeticError):
            red["lib"]["read"](BadData())

    def test_reject_coupling_to_zero(self):
        with self.assertRaises(ArithmeticError):
            red["eliminate"]([{1: red["ONE"]}, {}], 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
