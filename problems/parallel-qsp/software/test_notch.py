"""Independent defenses against wrong support, depth or serial response."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import unittest

from basis_check import frequencies, packing, verify_lp
from cases import transform
from notch import audit, bounds, dual, entries
from serial import serial_chebyshev
from verify import read
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class NotchTests(unittest.TestCase):
    def test_weighted_optimum(self):
        (_, (row, _, (lo, hi))), (tv, values) = audit()
        self.assertEqual(row, (1, 8, 25, 10, 1))
        self.assertGreater(min(values)**2, Q(301, 100))
        self.assertLessEqual(max(tv)**2, 6)
        p = transform("notch", 4, 2)
        cert = read(ROOT/"results"/"notch-4-2-0.lp.json")
        (a, b), depth, count = verify_lp(p, 2, 4, True, cert["4-1"])
        self.assertEqual(depth, 4)
        self.assertLessEqual(a, lo**2)
        self.assertGreaterEqual(b, hi**2)
        self.assertGreater(a, Q(329, 100))
        self.assertLess(b, Q(330, 100))
        # The cap-four amplitude is larger than the unbounded optimum.
        c, _, _ = verify_lp(p, 2, 4, False, cert["4-0"])
        self.assertEqual(c, (Q(2101, 2000),)*2)
        self.assertGreater(c[0], Q(383917, 375000))

    def test_independent_autocorrelations(self):
        for weighted in [False, True]:
            y = entries(weighted)
            for n in range(5):
                for w in combinations_with_replacement(range(1, 10), n):
                    # Independent polynomial multiplication via subset frequencies.
                    a = frequencies(w)
                    v = [Q(-1), 0, 0, 0]
                    for j, row in enumerate(y):
                        if j >= len(a):
                            continue
                        for i, b in enumerate(row):
                            v[i] += Q(a[j]*(1+int(j > 0)), 4**n)*(b+int(i == 0))
                    lo, hi = bounds(v)
                    cap = 1+(packing(w, 2) if weighted else 0)
                    self.assertGreaterEqual(lo, -1)
                    self.assertLessEqual(hi*hi, cap+Q(1, 10**12))
            y[4] = (6, 0, 0, 0)
            with self.assertRaises(ArithmeticError):
                dual(weighted, y)

    def test_zero_at_two_thirds(self):
        from replay import check_case, decimal
        case = ("notch", 4, 2, 0)
        row, states = check_case(ROOT/"results", case)
        self.assertEqual(row["direct_depth_bound"], 2)
        self.assertEqual(len(states), 3)
        self.assertLess(Q(states[0]["selected_variance_hi"]), Q(1, 5))
        with self.assertRaises(ValueError):
            decimal(0.0)

    def test_random_chebyshev(self):
        p = transform("amplify", 6, 2)
        c, a, (lo, hi) = serial_chebyshev(p, 2)
        self.assertEqual(c, 0)
        self.assertEqual(a, Q(4*13461+16551+3749+1490+414+35+1, 65536))
        self.assertTrue(Q(3584, 1000) < lo <= hi < Q(3585, 1000))
        # Restore the constant coefficient without sampling it.
        c, a, (lo, hi) = serial_chebyshev([1], 3)
        self.assertEqual((c, a), (Q(1, 2), Q(1, 2)))
        self.assertTrue(lo <= Q(3, 4) <= hi)


if __name__ == "__main__":
    unittest.main()
