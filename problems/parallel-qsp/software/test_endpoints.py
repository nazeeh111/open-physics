"""Check the endpoint subclass against labelled allocation and coefficient calculations."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random
import unittest

from algebra import evaluate
from endpoint import solve
from endpoint_check import inspect_endpoint, polynomial
from search import run
from solve import create
from verify import check


def exact(r, k):
    n = len(r)
    cap = (n+k-1)//k
    best = None
    for assignment in product(range(k), repeat=n):
        if any(assignment.count(g) > cap for g in range(k)):
            continue
        a = prod(max(1, prod(r[i] for i in range(n) if assignment[i] == g))
                 for g in range(k))
        if best is None or a < best:
            best = a
    return Q(best, max(1, prod(r)))


def cover_instance(h, sets):
    b = 16*(len(sets)+2)
    q = [1+Q(1, b**i) for i in range(1, 3*h+1)]
    a = [prod(q[i] for i in row) for row in sets]
    a.append(1/prod(q))
    a.append(1/prod(a))
    return a+[Q(1)]*abs(len(sets)-2*h)


class EndpointTests(unittest.TestCase):
    def test_exact_cover(self):
        universe = range(6)
        choices = list(combinations(universe, 3))
        rng = Random(4)
        outcomes = set()
        for n in range(2, 7):
            for _ in range(4):
                sets = rng.sample(choices, n)
                r = cover_instance(2, sets)
                yes = any(set(a).isdisjoint(b) for a, b in combinations(sets, 2))
                outcomes.add(yes)
                self.assertEqual(prod(r), 1)
                self.assertTrue(all(Q(3, 5) <= x <= Q(5, 3) for x in r))
                self.assertEqual(exact(r, 2) == 1, yes)
        self.assertEqual(outcomes, {True, False})

    def test_three_partition(self):
        # All items in (5,10) with prescribed sum 40.
        q = Q(81, 80)
        for row, yes in [([6, 6, 6, 6, 8, 8], True), ([6, 6, 7, 7, 7, 7], True),
                         ([6, 6, 6, 6, 7, 9], False)]:
            values = [q**a for a in row+[-20, -20]]
            self.assertEqual(prod(values), 1)
            opt = exact(values, 2)
            self.assertEqual(opt == 1, yes)
            self.assertTrue(yes or opt >= q)
            proof = solve(values, 2, Q(1, 160))
            _, high = inspect_endpoint(values, 2, proof)
            self.assertEqual(high == 1, yes)

    def test_large_odd_bins(self):
        # Each of the two bins has 47 odd exponents. Zero sum is impossible
        # inside one bin. Pair cancellation and a final +/-1 attain the bound.
        q = Q(129, 128)
        r = [q**i for i in (1, 3, 5) for _ in range(16 if i < 5 else 15)]
        r.extend(1/x for x in r[:])
        self.assertEqual(len(r), 94)
        proof = solve(r, 2, Q(1, 100))
        lo, hi = inspect_endpoint(r, 2, proof, Q(1, 100))
        self.assertTrue(lo <= q == hi)

    def test_optimum_and_rounded_gap(self):
        rng = Random(15)
        for k in (1, 2, 3, 4):
            for n in (2, 4, 7):
                r = [Q(rng.randrange(6, 17), 10) for _ in range(n)]
                p = polynomial(r)
                self.assertEqual(max(evaluate(p, 1), evaluate(p, -1)), 1)
                proof = solve(r, k, Q(1, 10))
                lo, hi = inspect_endpoint(r, k, proof, Q(1, 10), p)
                self.assertTrue(lo <= exact(r, k) <= hi <= Q(11, 10)*lo)
                proof["ticks"][0] += 1
                with self.assertRaisesRegex(ValueError, "rounding"):
                    inspect_endpoint(r, k, proof)
        r = [Q(4, 3), Q(3, 4), Q(6, 5), Q(5, 6), Q(5, 4), Q(4, 5)]
        p = polynomial(r)
        doc, data = create(p, 2, sample=12)
        run(data, doc["job"])
        lo, hi = check(doc, p, 2, True)["optimal_squared"]
        self.assertTrue(lo <= exact(r, 2) <= hi)


if __name__ == "__main__":
    unittest.main()
