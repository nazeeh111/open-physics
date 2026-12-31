#!/usr/bin/env python3
"""Deterministic finite checks for the interval arithmetic and root isolation."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from random import Random
import unittest

from check import Box, SCALE, isolate


def samples(a):
    return (Fraction(a.lo, SCALE), a.midpoint(), Fraction(a.hi, SCALE))


class Intervals(unittest.TestCase):
    def enclosed(self, x, box):
        self.assertLessEqual(box.lo, x*SCALE)
        self.assertLessEqual(x*SCALE, box.hi)

    def test_signed_boxes(self):
        rng = Random(813)

        def box():
            return Box(*sorted(rng.randint(-100*SCALE, 100*SCALE) for _ in range(2)))

        for _ in range(400):
            a, b = box(), box()
            for x, y in product(samples(a), samples(b)):
                self.enclosed(x+y, a+b)
                self.enclosed(x-y, a-b)
                self.enclosed(x*y, a*b)
                if not b.lo <= 0 <= b.hi:
                    self.enclosed(x/y, a/b)
                if a.lo > 0:
                    root = a.sqrt()
                    self.assertLessEqual(root.lo**2, x*SCALE**2)
                    self.assertLessEqual(x*SCALE**2, root.hi**2)

    def test_denominator_containing_zero(self):
        with self.assertRaisesRegex(ValueError, "zero denominator"):
            _ = 1 / Box(-1, 2)

    def test_perturbed_center_rejected(self):
        data = json.loads(Path(__file__).with_name("roots.json").read_text())
        center = [Box.enclose(s) for s in data["increasing"]]
        center[2] += Box.enclose("1e-28")
        with self.assertRaisesRegex(ValueError, "central correction"):
            isolate(center)


if __name__ == "__main__":
    unittest.main()
