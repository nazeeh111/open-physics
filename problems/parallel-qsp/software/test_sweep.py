"""Independent checks of path coverage, rational entries and witness errors."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import unittest
from decimal import Decimal, localcontext

from algebra import mul, power
from cases import transform
from solve import create
from sweep import approximate, diagram, path_minimum
from sweep_check import audit, log_check, score_interval
from verify import check, read
from search import run

ROOT = Path(__file__).resolve().parents[1]


class SweepTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.name = "cheb-4-3-0.json"
        cls.source = read(ROOT/"results"/cls.name)
        cls.proof = read(ROOT/"approximations"/cls.name)
        cls.p = transform("cheb", 4, 3)

    def test_slack(self):
        answer = audit(self.source, self.proof, self.p, 3, "1/4")
        self.assertEqual(sorted(map(len, self.proof["witness"]["bins"])), [0, 2, 2])
        self.assertEqual((answer["states"], answer["probes"]), (182, 129))
        lo, hi = answer["bounds"]
        self.assertLess(lo, 34)
        self.assertGreater(hi, 33)
        self.assertLessEqual(hi, Q(5, 4)*lo)

    def test_bad_log_and_linkage(self):
        for edit, message in [
                (lambda d: d["matrix"][0].__setitem__(2, d["matrix"][0][2]+4), "logarithm"),
                (lambda d: d["matrix"][2].pop(), "matrix width"),
                (lambda d: d["left"]["edges"][1].pop(), "transition row"),
                (lambda d: d["right"]["edges"][1][0].__setitem__(0, 0), "over capacity"),
                (lambda d: d["left"]["edges"][1][0].__setitem__(1, 3), "transition error"),
                (lambda d: d["left"]["edges"][1][0].__setitem__(1, 2), "wrong loads"),
                (lambda d: d.update(score=d["score"]-1), "path optimality"),
                (lambda d: d["witness"]["bins"].reverse(), "witness allocation")]:
            obj = deepcopy(self.proof)
            edit(obj)
            with self.assertRaisesRegex(ValueError, message):
                audit(self.source, obj, self.p, 3, "1/4")
        for expected, k, eps in [(self.p, 3, "1/3"), (self.p, 2, "1/4"), ([1], 3, "1/4")]:
            with self.assertRaises(ValueError):
                audit(self.source, self.proof, expected, k, eps)

    def test_large_and_small_dyadic(self):
        # Proposals for x/y=2^(+/- 200), including negative logarithms.
        for sign in [-1, 1]:
            a, b = ((1 << 200, 1) if sign > 0 else (1, 1 << 200))
            log_check(sign*69314718, a, b, 10**6)
            with self.assertRaises(ValueError):
                log_check(sign*69314721, a, b, 10**6)

    def test_score_interval(self):
        out = score_interval(12, 8, [[0]], 1)
        self.assertTrue(all(type(t) is Q for t in out))
        self.assertEqual(out, score_interval(12, 8, [[0]], Q(1)))
        with localcontext() as ctx:
            ctx.prec = 75
            for p in (0, 2, 7, 69, 420):
                for eps in (Q(1, 3), Q(1, 100000), Q(1)):
                    a, b = score_interval(p, 11, [[0]], eps)
                    dec = lambda q: Decimal(q.numerator)/Decimal(q.denominator)
                    value = dec(Q(2*p, 11))
                    self.assertLessEqual(dec(a), max(Decimal(0), value-dec(eps)/4).exp())
                    self.assertGreaterEqual(dec(b), (value+dec(eps)/4).exp())
                    self.assertLessEqual(b, a*(1+eps))

    def test_joined_path_score(self):
        # All probes can be in one block or at either end. Exhaustive
        # enumeration is independent of how the two graphs are joined.
        for rows in ([[0, 1, 4], [9, 0, 2], [0, 1, 4], [-6, 8, -1], [1, 0, 0]],
                     [[0, 1, 1]]*5):
            for k in (2, 3):
                n = len(rows)
                m = (n+k-1)//k
                def score(w):
                    return sum(max(sum(rows[i][p] for i in range(n) if w[i] == c)
                                   for p in range(3)) for c in range(k))
                best = min(score(w) for w in product(range(k), repeat=n)
                           if max(w.count(c) for c in range(k)) <= m)
                for levels in ([0, 0, 0], [5, 5, 5], [0, 2, 5], [1, 1, 4]):
                    for error in (0, 1):
                        a, f = diagram(rows, k, levels, error, False)
                        b, g = diagram(rows, k, levels, error, True)
                        val, word = path_minimum(a, b, f, g, levels, k)
                        self.assertLessEqual(abs(val-best), n*k*error)
                        self.assertLessEqual(abs(val-score(word)), n*k*error)
                        self.assertLessEqual(max(word.count(c) for c in range(k)), m)

    def test_repeated_ties_and_outside_interval(self):
        for p, k in [(mul(power([0, 0, 1], 2), [1, 0, 1]), 2),
                     (mul(power([1, 1], 4), power([-1, 1], 4)), 3),
                     (mul(power([3, 1], 4), power([-3, 1], 4)), 2)]:
            doc, data = create(p, k, sample=4)
            proof = approximate(doc, "2/5")
            ans = audit(doc, proof, p, k, Q(2, 5))
            run(data, doc["job"])
            a, b = check(doc, p, k, True)["optimal_squared"]
            self.assertLessEqual(ans["bounds"][0], b)
            self.assertGreaterEqual(ans["bounds"][1], a)
            self.assertLessEqual(ans["achieved"][1], Q(7, 5)*a)


if __name__ == "__main__":
    unittest.main()
