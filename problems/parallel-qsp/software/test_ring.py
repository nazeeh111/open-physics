"""Countertests and independent finite checks for the sorting certificates."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
import json
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from ring import solve
from ring_check import parse, pi_interval, cosine, ratios, read, verify
from ring_batch import expanded


class RingTests(unittest.TestCase):
    def test_shape_and_types(self):
        for src in ([2, 2, 0, 10, "1/32", 0], [1, 2, 2, 6, "1/32", 0],
                    [2, 3, 1, 10, "1/32", 0], [1, 3, 1, 6, "1/8", "1/8"],
                    [1, True, 1, 2, "1/32", 0], [1, 2, 1, 4, 0.01, 0],
                    [2, 2, 1, 0, "1/16", 0], [1, 2, 1, 6, "-1/16", 0]):
            with self.assertRaises(ValueError):
                parse(src)
        with TemporaryDirectory() as folder:
            path = Path(folder)/"input.json"
            path.write_text('{"a":1,"a":1}', encoding="utf8")
            with self.assertRaisesRegex(ValueError, "duplicate key"):
                read(path)

    def test_repetition_and_slack(self):
        for d, k, p, m in ((1, 2, 1, 16), (2, 2, 1, 32), (2, 3, 1, 15), (2, 4, 2, 16)):
            c = Q(1, 64)
            src = [d, k, p, m, str(c), 0]
            doc, ans = solve(src, 88)
            self.assertEqual(ans["cap"], d*m//k+1)
            self.assertEqual(ans["degree"], 2*(d*m+p))
            self.assertEqual(ans["proof"], "sorted")
            exact = ((1+c)/(1-c))**(2*m*(k-p)//k)
            self.assertTrue(ans["K_squared"][0] <= exact <= ans["K_squared"][1])
            self.assertEqual(verify(src, json.loads(json.dumps(doc)), 88), ans)
            self.assertIsNone(ans["perturbation_bits"])

    def test_clipped_body_and_moment(self):
        for d in (1, 2):
            for r in ("0", "1/32", "1/16"):
                src = [d, 2, 1, 8, "1/32", r]
                _, ans = solve(src)
                p = expanded(src)
                p0 = expanded(src[:-1]+[0])
                self.assertEqual(len(p), ans["degree"]+1)
                self.assertEqual(sum(p), 1)
                diff = list(a-b for a,b in zip(p, p0))
                for t in range(-64, 65):
                    x = Q(t,64)
                    val = sum(a*x**j for j,a in enumerate(p))
                    self.assertTrue(0 <= val <= 1)
                    if ans["perturbation_bits"] is not None:
                        self.assertLessEqual(abs(sum(a*x**j for j,a in enumerate(diff))),
                                             Q(1, 2**ans["perturbation_bits"]))
                    if x >= 0:
                        e = abs(val-x**ans["target_power"])
                        self.assertLessEqual(e, ans["positive_interval_error"])
                        self.assertLessEqual(x*e, ans["trace_bias"])
                if r == "1/16":
                    self.assertEqual(ans["K_squared"], (1, 1))
                    self.assertEqual(ans["trials"], 73780)

    def test_exact_angles(self):
        B = 1 << 160
        l,h = pi_interval(B)
        self.assertLess(Q(333,106), Q(l,B))
        self.assertLess(Q(h,B), Q(355,113))
        lo,hi = cosine(0,2,B)
        self.assertTrue(0 < lo and 2*lo**2 <= B**2 <= 2*hi**2)
        lo,hi = cosine(1,2,B)
        self.assertTrue(hi < 0 and 2*hi**2 <= B**2 <= 2*lo**2)
        # Odd orders include an exactly imaginary direction.
        for m in (3,7,13):
            j = next(i for i in range(m) if (4*i+1) % (2*m) == m)
            lo,hi = cosine(j,m,B)
            self.assertTrue(lo <= 0 <= hi)

    def test_individual_preimages(self):
        src = [2, 2, 1, 8, "1/32", "1/32"]
        doc, ans = solve(src)
        B = 1 << 132
        # The grouped certificate must also lower-bound all choices of at
        # least eight individual preimages in the bin with no exception.
        v = [x for x,y in ratios(8, Q(1,32), Q(1,32), B) for _ in (0,1)]
        self.assertGreater(min(v), B)
        trial = min(prod(c) for c in combinations(v, 8))
        self.assertGreaterEqual(Q(trial, B**8), ans["K_squared"][0]**2)
        self.assertLessEqual(Q(trial, B**8), ans["K_squared"][1]**2)

    def test_tampering(self):
        src = [2, 2, 1, 8, "1/32", "1/32"]
        doc, _ = solve(src)
        bad = deepcopy(doc)
        bad["bins"][0][0] = bad["bins"][1][0]
        with self.assertRaisesRegex(ValueError, "partition"):
            verify(src, bad)
        bad = deepcopy(doc)
        bad["bins"].reverse()
        with self.assertRaisesRegex(ValueError, "cutoff"):
            verify(src, bad)
        bad = deepcopy(doc)
        bad["bins"][0][0] = False
        with self.assertRaises(ValueError):
            verify(src, bad)
        with self.assertRaisesRegex(ValueError, "mismatch"):
            verify(src[:-1]+[0], doc)
        with self.assertRaisesRegex(ValueError, "whole norm"):
            solve([2, 2, 1, 64, "1/8", 0])
        with self.assertRaises(ValueError):
            verify(src, doc, 7)

    def test_sharp_threshold_and_resources(self):
        def prefix(src):
            m = src[3]
            idx = sorted(range(m), key=lambda j: abs(4*j+1-2*m))
            return dict(format="pqsp-rings-1", input=src, bins=[idx[:m//2], idx[m//2:]])
        src = [1, 2, 1, 26, "1/16", "1/16"]
        a = verify(src, prefix(src))
        self.assertEqual(a["proof"], "sorted")
        self.assertEqual((a["trials"], a["copies"], a["depth"], a["total_queries"]),
                         (776373, 1552746, 28, 41924142))
        self.assertIsNone(a["signed_A_bound"])
        src = [2, 2, 1, 14, "3/64", "5/64"]
        b = verify(src, prefix(src))
        self.assertEqual((b["K_squared"], b["perturbation_bits"]), ((1, 1), 101))
        self.assertEqual((b["depth"], b["total_queries"]), (15, 73780*29))
        self.assertTrue(Q(27865, 1000) < b["signed_A_bound"] < Q(27866, 1000))
        for d, m in ((2, 32), (1, 62)):
            bad = [d, 2, 1, m, "1/128", "15/128"]
            with self.assertRaisesRegex(ValueError, "right maximum unproved"):
                verify(bad, prefix(bad))

    def test_both_regimes(self):
        hard, _ = solve([2,2,1,16,"1/32",0])
        inp = [2,2,1,16,"1/32","1/16"]
        soft, a = solve(inp)
        self.assertEqual(a["K_squared"], (1,1))
        self.assertGreater(a["perturbation_bits"], 120)
        self.assertEqual(verify(inp, soft, 128)["K_squared"], (1,1))
        with self.assertRaisesRegex(ValueError,"mismatch"):
            verify(inp, hard)


if __name__ == "__main__":
    unittest.main()
