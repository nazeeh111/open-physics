"""The constructive allocation, exact finite prices and their limits."""

import random
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import pairwise

from angular_loads import allocate, certificate, rows, walk
from load_check import check
from odd_words import value, verify_identity


class PrescribedTests(unittest.TestCase):
    def test_small_and_repeated(self):
        rng = random.Random(659)
        for m in range(1, 31):
            for p in (1, 3, 26, 10**12 + 1):
                k = min(rng.randrange(1, 13), m * p)
                angles = [Q(rng.randrange(0, 13), 12) for _ in range(m)]
                dividers = sorted(rng.sample(range(1, m * p), k - 1))
                loads = [b - a for a, b in pairwise([0, *dividers, m * p])]
                a = allocate(angles, p, loads)
                self.assertEqual([sum(r) for r in a], loads)
                self.assertEqual(list(map(sum, zip(*a))), [p] * m)
                self.assertTrue(all(u >= 0 for r in a for u in r))

    def test_angular_discrepancy(self):
        for n in (8, 21, 43, 79, 117):
            # Many coincident roots including both endpoints.
            angles = [Q((i * 11) // (n - 1), 11) for i in range(n)]
            gap = max(b - a for a, b in pairwise(angles))
            for t in {1, 2, n // 4, n // 2, 2 * n // 3, n - 2, n - 1}:
                eta = Q(min(t, n - t), n)
                E = D = Q(0)
                for j, take in enumerate(walk(angles, t)):
                    D += take - Q(t, n)
                    self.assertLess(abs(D), 1)
                    if j + 1 < n:
                        E += D * (angles[j + 1] - angles[j])
                        self.assertLessEqual(abs(E), gap * (4 + 2 / eta))
                self.assertEqual(D, 0)

    def test_three_pieces_and_wrap(self):
        r = rows(97, [145, 49])
        self.assertEqual([sum(t for t, _ in row) for row in r], [97, 97])
        self.assertEqual(sum(t for row in r for t, i in row if i == 0), 145)
        spec = [97, 2, [145, 49]]
        points = [Q(2 * j + 1, 194) for j in range(97)]
        a = allocate(points, spec[1], spec[2])
        self.assertEqual(list(map(sum, a)), spec[2])

    def test_exact_cases(self):
        for spec, expected in [
            ([1, 4, [1, 3]], 1),
            ([9, 1, [3, 6]], 3),
            ([9, 3, [3, 24]], Q(2187, 1024)),
            ([7, 15, [35, 35, 35]], 1),
        ]:
            doc = certificate(spec)
            a, b = check(doc, spec)
            self.assertLessEqual(a, expected)
            self.assertLessEqual(expected, b)
            self.assertLess(b - a, Q(1, 10**12))

    def test_invalid_inputs(self):
        for angles, p, loads in [
            ([0, 1], 1, [1]),
            ([0, 1], 1, [0, 2]),
            ([0, 1.0], 1, [1, 1]),
            ([-1, 1], 1, [1, 1]),
            ([0, 1], False, [1, 1]),
        ]:
            with self.assertRaises(ValueError):
                allocate(angles, p, loads)
        spec = [9, 3, [3, 24]]
        proof = certificate(spec)
        for bad in (
            lambda a: a["counts"][0].reverse(),
            lambda a: a["peaks"][1].pop(),
            lambda a: a["counts"][1].__setitem__(0, True),
            lambda a: a["centers"].__setitem__(1, 0),
        ):
            mutated = deepcopy(proof)
            bad(mutated)
            # The first list is palindromic. Move a copy to a different root.
            if mutated == proof:
                u = mutated["counts"][0]
                u[0], u[1] = u[1], u[0]
            with self.assertRaises(ValueError):
                check(mutated, spec)

    def test_prices(self):
        for m, p in ((3, 1), (5, 1), (9, 1), (3, 5), (7, 5), (3, 7), (5, 9)):
            self.assertEqual(verify_identity(m, p), value(m, p))
        self.assertEqual(verify_identity(3, 3), Q(21, 8))
        self.assertEqual(verify_identity(5, 3), Q(43, 16))
        with self.assertRaises(ValueError):
            value(7, 3)


if __name__ == "__main__":
    unittest.main()
