#!/usr/bin/env python3
"""Regression tests using the extended integer factors. Run without -O."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
from runpy import run_path
import io
import unittest

HERE = Path(__file__).resolve().parent
APP = run_path(str(HERE / "bound.py"))
L, V, PAY, C = (APP[k] for k in ("L", "V", "PAY", "CORR"))
DIRECT = run_path(str(HERE / "direct.py"))


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = L["read_source"]()

    def test_ledger(self):
        raw = L["supplied"]()
        self.assertEqual(len(L["validate"](raw)), L["COUNT"])
        with self.assertRaisesRegex(ValueError, "digest"):
            L["validate"](b"-" + raw)
        with self.assertRaisesRegex(ValueError, "digest"):
            L["validate"](raw[:-1])

    def test_ordinary(self):
        # Compare the C++ and the unlimited integer implementations on a
        # restriction of each factor. Include different rows and signed entries.
        blocks = []
        want = Counter()
        for desc, f in self.doc["squares"]:
            ids = [j*(len(f)-1)//22 for j in range(23)]
            block = [[desc[i] for i in ids], [f[i][:15] for i in ids]]
            blocks.append(block)
            V["squares"](want, block)
        self.assertTrue(min(want.values()) < 0 < max(want.values()))
        self.assertEqual(APP["ordinary"](sorted(want), blocks), want)
        blocks[0][1][0][0] = 1 << 44
        with self.assertRaisesRegex(ValueError, "factor entry"):
            APP["table"](io.StringIO(), sorted(want), blocks)

    def test_rows(self):
        with self.assertRaisesRegex(ValueError, "forbidden"):
            V["checked_row"]([0, [49], []])
        with self.assertRaisesRegex(ValueError, "non-integer"):
            V["checked_row"]([True, [], []])
        with self.assertRaisesRegex(ValueError, "unreduced"):
            V["checked_key"]([0, 1, [1, 2], []])
        # The projection, with its signs, is not the identity.
        spec, desc, f = next(p for p in self.doc["centers"] if max(p[0][4:]) > 0)
        cen, expanded = DIRECT["lift"](desc, spec)
        self.assertEqual({x[-1] for x in cen}, {-1, 1})
        self.assertTrue(expanded)

    def test_signed_changes(self):
        blocks = PAY["data"](self.doc)
        self.assertEqual(PAY["by_frame"](blocks), PAY["FEES"])
        z, scale = blocks[0][2][0]
        blocks[0][2][0] = (z+1, scale)
        with self.assertRaises(ValueError):
            PAY["by_frame"](blocks)

    def test_correction(self):
        dt = L["read_large"]()
        tail = L["TAIL"]
        a, r = C["correction"](dt, tail)
        self.assertEqual(a, C["INCREMENTS"])
        self.assertEqual(r, C["CLASSES"])
        k = next(iter(dt))
        dt[k] += 1
        with self.assertRaisesRegex(ValueError, "corrected totals"):
            C["correction"](dt, tail, second=False)

    def test_final(self):
        DIRECT["cost"](self.doc)
        c = C["projection"](self.doc)
        args = (L["DIAG"], C["INCREMENTS"], C["CLASSES"], PAY["FEES"], c)
        u = C["final"](*args)
        self.assertLess(u, Fraction(574891572, 10**9))
        with self.assertRaisesRegex(ValueError, "final comparison"):
            C["final"](*args[:-1], c+1)
        rem = dict(args[2])
        rem[1, 2] = -rem[1, 2]
        with self.assertRaisesRegex(ValueError, "prices"):
            C["final"](*args[:2], rem, *args[3:])


if __name__ == "__main__":
    unittest.main(verbosity=2)
