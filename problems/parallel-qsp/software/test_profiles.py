"""Independent exhaustive prices on intervals, adversarial multiplicities and tampering."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import prod
import unittest

from profiles import average, possible, solve
from profiles_check import check, height, lowest_two, parse


def powers(u):
    # The maximum squared norm for roots at -1,1 occurs in their barycenter.
    if not sum(u):
        return Q(1)
    return prod(Q(2*t, sum(u))**(2*t) for t in u)


def outside(u):
    # The log of each squared factor is convex on [-1,1] for these heights.
    return max(prod(((x-a)**2+b)**t for (a, b), t in zip(
               [(-1, 5), (1, Q(9, 2)), (Q(1, 3), 8)], u)) for x in (-1, 1))


def exhaust(m, k, price):
    cap = (sum(m)+k-1)//k
    bins = [u for u in product(*(range(i+1) for i in m)) if sum(u) <= cap]
    return min(prod(price(u) for u in p) for p in product(bins, repeat=k)
               if tuple(map(sum, zip(*p))) == tuple(m))/price(m)


class ProfileProofs(unittest.TestCase):
    def test_exhaustive(self):
        for k in (1, 2, 3, 4):
            for m in [(2, 1), (3, 4), (4, 4), (1, 4), (1, 1)]:
                spec = [[-1, 0, m[0]], [1, 0, m[1]]]
                d = solve(spec, k)
                a, b = check(d, spec, k, 24)["squared"]
                target = exhaust(m, k, powers)
                self.assertLessEqual(a, target)
                self.assertLessEqual(target, b)
                self.assertEqual(target, prod(powers(u) for u in d["allocation"])/powers(m))
        for k in (2, 3, 4):
            spec = [[-1, 5, 2], [1, "9/2", 2], ["1/3", 8, 1]]
            d = solve(spec, k)
            outcome = check(d, spec, k, 24)
            target = exhaust((2, 2, 1), k, outside)
            self.assertEqual((target, target), outcome["squared"])
            self.assertTrue(outcome["exact"])

    def test_slack_and_unbalanced(self):
        spec = [[-1, 0, 5], [1, 0, 5]]
        d = solve(spec, 3)
        self.assertTrue(check(d, spec, 3, 24)["exact"])
        self.assertEqual(sorted(map(sum, d["allocation"])), [2, 4, 4])
        r = [[2, 0, 10], ["22/9", 0, 11], [-2, 0, 19]]
        d = solve(r, 2)
        out = check(d, r, 2, 24)
        self.assertEqual(out["bins"], 130)
        self.assertEqual(d["allocation"], [[0, 11, 9], [10, 0, 10]])
        self.assertTrue(out["exact"])
        self.assertEqual(out["squared"][0], 1)

    def test_support_reduction(self):
        c = [(0, 6), (6, 0), (2, 4), (5, 1), (5, 1), (3, 3)]
        reduced = average(c)
        self.assertLessEqual(len(set(reduced)), 4)
        self.assertEqual(list(map(sum, zip(*c))), list(map(sum, zip(*reduced))))
        self.assertEqual(len(c), len(reduced))
        self.assertLess(prod(map(powers, reduced)), prod(map(powers, c)))
        self.assertTrue(all(sum(u) == 6 for u in reduced))
        self.assertEqual(list(possible((3, 4), 7, 1, 7)), [(3, 4)])

    def test_second_cheapest(self):
        # Reflection may identify bins whose one-point samples have different prices.
        for counts in [(2, 3), (4, 3), (3, 3)]:
            k = 3
            bins = list(possible(counts, sum(counts), k, (sum(counts)+k-1)//k))
            costs = {v: 3+v[0]**2+2*v[1] for v in bins}
            sig = {v: min(v, v[::-1]) for v in bins}
            actual = lowest_two(counts, k, costs, sig)
            full = {}
            for p in product(bins, repeat=k):
                if tuple(map(sum, zip(*p))) == counts:
                    val = prod(costs[u] for u in p)
                    key = tuple(sorted(sig[u] for u in p))
                    full[key] = min(val, full.get(key, val))
            self.assertEqual(actual, sorted((v, key) for key, v in full.items())[:2])

    def test_close_winner(self):
        # Tiny perturbation breaks a tie in endpoint costs. Height separates exact ties.
        spec = [[-1, 9, 1], [1, 9, 1], ["1/100000000000", 8, 1]]
        d = solve(spec, 2)
        g = height(parse(spec), 3, 2, [tuple(u) for u in d["allocation"]])
        self.assertGreater(g, 24)
        self.assertTrue(check(d, spec, 2, 24)["exact"])
        tie = [[-1, 0, 1], ["-3/5", 0, 1], [1, 0, 1]]
        self.assertFalse(check(solve(tie, 2), tie, 2, 24)["exact"])

    def test_malformed(self):
        spec = [[0, 0, 2], [1, 1, 1]]
        p = [0, 0, 0, 0, 2, -2, 1]
        d = solve(spec, 2)
        check(d, spec, 2, 24, p)
        for change in [lambda s: s["samples"].pop(),
                       lambda s: s["samples"].append(s["samples"][0]),
                       lambda s: s["samples"][0].__setitem__(1, 1 << 80),
                       lambda s: s.update(bits=4),
                       lambda s: s.update(types=[[0, "1/3", 3]]),
                       lambda s: s["allocation"][0].__setitem__(1, 2)]:
            m = deepcopy(d)
            change(m)
            with self.assertRaises(ValueError):
                check(m, spec, 2, 24)
        for r, k, gap, a in [(spec, 2, 20, p), (spec, 1, 24, p), (spec, 2, 24, p[:-1]),
                             (spec, 2, 24, [-i for i in p]), ([[0, 0, 3]], 2, 24, None)]:
            with self.assertRaises(ValueError):
                check(d, r, k, gap, a)
        for s in [[[0, 0, False]], [[0, -1, 4]], [[0, 0, 1], [0, "0/3", 2]]]:
            with self.assertRaises(ValueError):
                solve(s, 2)


if __name__ == "__main__":
    unittest.main()
