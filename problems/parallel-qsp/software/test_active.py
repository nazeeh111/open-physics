"""Check adaptive pricing against independently verified full signed programs."""

from copy import deepcopy
from fractions import Fraction as Q
import unittest

from basis import certificate, reprice
from basis_check import verify_lp
from ring_batch import expanded


class ActivePricing(unittest.TestCase):
    def test_compare(self):
        for k, n in ((2, 4), (2, 6), (3, 6)):
            poly = expanded([2,k,1,n,"1/32","0"])
            h = 2*n//k+1
            for paid in (False, True):
                old = verify_lp(poly, k, h, paid, certificate(poly, k, h, paid))
                proof = certificate(poly, k, h, paid, adaptive=True)
                new = verify_lp(poly, k, h, paid, proof)
                self.assertEqual(new[0][0], old[0][0])
                self.assertEqual(new[2], old[2])
                twice = [2*x for x in poly]
                bigger = reprice(twice, k, h, paid, proof)
                self.assertIsNotNone(bigger)
                low = verify_lp(twice, k, h, paid, bigger)[0][0]
                self.assertEqual(low, (4 if paid else 2)*new[0][0])
                self.assertIsNone(reprice([-x for x in poly], k, h, paid, proof))

    def test_reject(self):
        poly = [0,0,Q(1)]
        p = certificate(poly, 2, 1, False, adaptive=True)
        self.assertIsNone(reprice([Q(1)], 2, 1, False, p))
        self.assertIsNone(reprice([Q(0)]*6+[Q(1)], 2, 1, False, p))
        bad = deepcopy(p)
        bad["coefficients"] *= 2
        self.assertIsNone(reprice(poly, 2, 1, False, bad))
        bad = deepcopy(p)
        bad["dual"][0] = "2"
        with self.assertRaises(ValueError):
            reprice(poly, 2, 1, False, bad)

    def test_separate_missing_column(self):
        poly = [0, 0, 0, 0, -1]
        proof = certificate(poly, 2, 2, False, adaptive=True)
        self.assertEqual(verify_lp(poly, 2, 2, False, proof)[0], (1, 1))
        self.assertIn([[1, 1], "-1"], proof["coefficients"])

    def test_batch_fallback_and_reuse(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from unittest.mock import patch
        from ring_batch import lp_control
        from verify import read
        cache = {}
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            cap = dict(cap=11)
            basic, target = [Q(1)], [0, 0, 0, 0, Q(1)]
            lp_control(basic, 2, root/"basic", cap, True, cache)
            for paid in (False, True):
                previous = cache[2, 11, paid]
                verify_lp(basic, 2, 11, paid, previous)
                self.assertIsNone(reprice(target, 2, 11, paid, previous))
            with patch("basis.certificate", wraps=certificate) as solve:
                out = lp_control(target, 2, root/"fresh", cap, True, cache)
                self.assertEqual(solve.call_count, 2)
                self.assertTrue(all(c.kwargs["adaptive"] for c in solve.call_args_list))
                twice = [2*x for x in target]
                lp_control(twice, 2, root/"reused", cap, True, cache)
                self.assertEqual(solve.call_count, 2)
            self.assertEqual(out, lp_control(target, 2, root/"fresh", cap, False, {}))
            for src, name in ((target, "fresh"), (twice, "reused")):
                saved = read(root/(name+".lp.json"))
                for price, key in ((False, "unit"), (True, "paid")):
                    verify_lp(src, 2, 11, price, saved[key])
