import copy
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, isqrt
from pathlib import Path
from random import Random
import unittest

from amplification import audit
from basis import appendix, reflect
from basis_check import all_words, frequencies, identity, packing, verify_lp
from bench import key, suite
from cases import transform
from export import export_solution
from pricing import separate
from responses import inspect
from rotations import acted, certify
from serial import serial_bound
from synthesize import build, LIMIT
from verify import check, common_peak, read, signature


RESULT = Path(__file__).resolve().parent.parent/"results"


def naive_words(k, h):
    def one(n, high):
        yield ()
        for j in range(1, min(n, high)+1):
            for w in one(n-j, j):
                yield (j,)+w
    return {tuple(sorted(sum(rows, ()))) for rows in combinations_with_replacement(one(h, h), k)}


class Resources(unittest.TestCase):
    def test_dictionary(self):
        rng = Random(11)
        for k, h in [(1, 5), (2, 3), (2, 6), (3, 4), (4, 3)]:
            words = naive_words(k, h)
            self.assertTrue(all(packing(w, k) <= h for w in words))
            dim = h*k+1
            for scale in [1, 256]:
                for i in range(14):
                    y = [rng.randrange(-4*scale, 4*scale+1) for _ in range(dim)]
                    if i == 0:
                        y = [scale]+[2*scale]*(dim-1)
                    den = 1+(i % 3)
                    def violation(w):
                        a = sum(x*t for x, t in zip(frequencies(w), y))
                        price = 1 if scale == 1 else isqrt((1+packing(w, k))*scale**2)
                        return abs(a) > 4**len(w)*den*price
                    brute = {w for w in words if violation(w)}
                    witnesses, _ = separate([Q(v, den) for v in y], k, h, scale, packing)
                    self.assertEqual(bool(brute), bool(witnesses))
                    self.assertTrue(set(witnesses) <= brute)
                    if brute:
                        with self.assertRaisesRegex(ValueError, "infeasible full dual"):
                            all_words(k, h, tuple(y), den, scale)
                    else:
                        self.assertEqual(all_words(k, h, tuple(y), den, scale), len(words))

    def test_basis_constructions(self):
        # The lowest residual of T6 = 2*T4*T2 - T2 must be retained.
        p = [1, 0, -18, 0, 48, 0, -32]
        identity(p, 2, list(appendix(p, 2).items()))
        for case in suite():
            _, d, k, _ = case
            p = transform(*case)
            words, _, peak = identity(p, k, list(reflect(p, k).items()))
            self.assertLessEqual(peak, (d+k-1)//k)
            self.assertLessEqual(max(map(len, words)), k)

    def test_global_cubic(self):
        amp, cost, table = audit()
        self.assertEqual(amp, Q(11941, 8192))
        self.assertTrue(Q("4.6534477") < cost[0] <= cost[1] < Q("4.6534478"))
        self.assertEqual(sum(x for x, _, _ in table), 107)
        spec = ("amplify", 6, 2, 0)
        d = read(RESULT/(key(spec)+".lp.json"))
        p = transform(*spec)
        self.assertEqual(verify_lp(p, 2, 6, False, d["6-0"])[0], (amp, amp))
        w, _, size = verify_lp(p, 2, 6, True, d["6-1"])
        self.assertEqual(size, 221)
        self.assertTrue(w[0] <= cost[0] <= cost[1] <= w[1])

    def test_exact_tags(self):
        z = [(-20, 0), (20, 0), (0, 50), (0, 50)]
        a, b = [[0, 2], [1], [3]], [[1, 3], [2], [0]]
        self.assertEqual(signature(a, z, True), signature(b, z, True))
        self.assertNotEqual(signature(a, z, False), signature(b, z, False))
        self.assertFalse(common_peak(a, z, 64, True))
        self.assertTrue(common_peak([[2], [], [3]], z, 64, False))
        for case in [("amplify", 6, 2, 0), ("cheb", 4, 3, 0)]:
            r = check(read(RESULT/(key(case)+".json")), transform(*case), case[2], True)
            self.assertTrue(r["winner_proved"])
            self.assertEqual(r["common_maximum"], case[0] == "amplify")

    def test_export_and_rotations(self):
        for spec in [("amplify", 6, 2, 0), ("moment", 8, 8, 1), ("cheb", 4, 3, 0)]:
            p, k = transform(*spec), spec[2]
            rec = read(RESULT/(key(spec)+".json"))
            resp = export_solution(rec)
            gates = build(resp)
            amp, errors, bias, full = certify(p, k, resp, gates)
            self.assertLess(max(errors), LIMIT)
            self.assertLessEqual(bias, full)
            self.assertGreaterEqual(amp, inspect(p, k, resp)[0])
            wrong = copy.deepcopy(resp)
            wrong["factors"][0]["definite_parity"] ^= True
            with self.assertRaisesRegex(ValueError, "parity"):
                inspect(p, k, wrong)
            wrong = copy.deepcopy(resp)
            wrong["factors"][0]["coefficients"][0] = ["2", "0"]
            with self.assertRaisesRegex(ValueError, "normalization"):
                inspect(p, k, wrong)
            wrong = copy.deepcopy(gates)
            wrong["gates"][0][0][4] += 1
            with self.assertRaisesRegex(ValueError, "nonunitary"):
                certify(p, k, resp, wrong)
            wrong = copy.deepcopy(gates)
            wrong["gates"][0][0][:4] = [-u for u in wrong["gates"][0][0][:4]]
            self.assertGreater(certify(p, k, resp, wrong)[1][0], 1)

    def test_selector_convention(self):
        g = [1, 0, 0, 0, 1]
        self.assertEqual(acted([g, g, g], False, 1)[1], (1, 0))
        self.assertEqual(acted([g, g, g], True, 2)[2], (1, 0))
        t = [0, 0, 1, 0, 1]
        self.assertEqual(acted([t, t], True, 1)[-1], (-1, 0))

    def test_serial(self):
        p = [Q(1), 0, Q(-2), 0, Q(1)]
        (a, b), c, n = serial_bound(p, 3)
        self.assertEqual(n, 6)
        self.assertEqual(c, b)
        # x^2(1-x^2)^2 attains 4/27 at 1/sqrt(3).
        self.assertLessEqual(a, Q(2, 27))
        self.assertGreaterEqual(b, Q(2, 27))

    def test_two_type_dual_sign(self):
        # For the middle entropy case the full dual must dominate every word
        # beyond the original 20-letter-total seed pool.
        case = ("entropy", 24, 2, 0)
        c = read(RESULT/(key(case)+".lp.json"))["12-1"]
        self.assertEqual(verify_lp(transform(*case), 2, 12, True, c)[2], 6563)
        # The number of survivors is a count of subsets, not full partitions.
        self.assertEqual(comb(24, 8), 735471)


if __name__ == "__main__":
    unittest.main()
