"""Adversarial checks and independent exhaustive small sublist searches."""

from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from itertools import combinations, pairwise
from math import acos, acosh, cosh, pi
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

import mesh_check
from algebra import mul, power
from mesh import solve
from mesh_check import UNIT, check, cutoffs
from solve import save


class TestMesh(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.poly = power([1, 0, -8, 0, 8], 2)  # T4 squared
        cls.doc = solve(cls.poly)

    def test_costs(self):
        scale, rows = check(self.doc, self.poly)
        for value, (lo, hi) in zip(
            (pi, 5 * pi / 8, 3 * pi / 8, 3 * pi / 8, pi / 4), rows, strict=True
        ):
            self.assertLess(lo / scale, value)
            self.assertLess(value, hi / scale)

    def test_complex(self):
        # The two nonreal pairs differ in both height and angle.
        poly = [1]
        pts = []
        for a, b in [(-1, 0), (1, 0), (0, 0), (1, 1), (-2, 1), (0, 3)]:
            poly = mul(poly, [a * a + b * b, -2 * a, 1])
            z = complex(a, b)
            l, r = abs(z + 1), abs(z - 1)
            pts.append((acos((l - r) / 2), acosh((l + r) / 2)))
        scale, rows = check(solve(poly), poly)

        def g(subset):
            a = sorted([0.0, pi] + [p for p, _ in subset])
            return max([y - x for x, y in pairwise(a)] + [h for _, h in subset])

        opt = pi
        for j, (lo, hi) in enumerate(rows):
            opt = min(opt, min(map(g, combinations(pts, j))))
            self.assertLess(lo / scale, opt)
            self.assertLess(opt, hi / scale)

    def test_height_limited(self):
        # At +/-1 an added point cannot cover the middle. The point 3i
        # controls the first improvement through its height.
        p = mul([9, 0, 1], power([-1, 0, 1], 2))
        scale, rows = check(solve(p), p)
        lo, hi = rows[-1]
        self.assertGreater(cosh(hi / scale), 10**0.5)
        self.assertLess(cosh(lo / scale), 10**0.5)
        self.assertEqual(
            check(solve(power([1, 0, 1], 6)))[1][1], check(solve([1, 0, 1]))[1][1]
        )

    def test_one_radian_boundary(self):
        e = 1 << 43
        self.assertLess(cutoffs(0, e)[0], UNIT)
        self.assertEqual(cutoffs(4 * e, e)[:2], (-UNIT, -UNIT))
        # Each true graph has the empty path at a threshold above pi.
        t = deepcopy(self.doc)
        t["blocks"][0]["lo"] = int(pi * e) + 2
        with self.assertRaisesRegex(ValueError, "path at lower"):
            check(t)

    def test_one_radian_straddle(self):
        for num, field, reason in (
            (2376274671264, "hi", "gap too large"),
            (2376274671265, "lo", "path at lower end"),
        ):
            c = Q(num, 2**42)
            p = mul([0, 0, 1], power([-c * c, 0, 1], 2))
            doc = solve(p)
            scale, rows = check(doc, p)
            self.assertLess(rows[-1][0], scale)
            self.assertGreater(rows[-1][1], scale)
            doc["blocks"][-1][field] = scale
            with self.assertRaisesRegex(ValueError, reason):
                check(doc, p)

    def test_input_binding(self):
        poly = ["0", "0", "1e4300"]
        doc = solve(poly)
        with TemporaryDirectory() as d:
            cert = str(Path(d) / "proof.json")
            path = str(Path(d) / "poly.json")
            save(doc, cert)
            save(poly, path)
            for rest in ([], ["--poly", path]):
                with (
                    redirect_stdout(StringIO()),
                    patch("sys.argv", ["mesh_check", cert, *rest]),
                ):
                    mesh_check.main()
            with (
                patch("sys.argv", ["mesh_check", cert, "--poly", ""]),
                self.assertRaises(OSError),
            ):
                mesh_check.main()
            for other in (None, [1, 0, 1]):
                save(other, path)
                with (
                    patch("sys.argv", ["mesh_check", cert, "--poly", path]),
                    self.assertRaises(ValueError),
                ):
                    mesh_check.main()

    def test_tamper(self):
        row = self.doc["blocks"][-1]
        mutations = [
            {"path": []},
            {"path": [0] * 4},
            {"path": [True]},
            {"path": [4]},
            {"through": 3},
            {"hi": row["lo"]},
            {"lo": row["lo"] // 2},
            {"lo": row["hi"], "hi": row["hi"] + 50},
        ]
        for fields in mutations:
            d = deepcopy(self.doc)
            d["blocks"][-1].update(fields)
            with self.assertRaises(ValueError):
                check(d)
        with self.assertRaises(ValueError):
            check(self.doc, [1, 0, 1])
        with self.assertRaises(ValueError):
            check(self.doc, bits=42)
        with self.assertRaises(ValueError):
            solve([-1, 0, -1])

    def test_repeat_and_far(self):
        d = solve([10**100, 0, 1])
        self.assertEqual(len(d["blocks"]), 1)
        d["blocks"][0]["through"] = 0
        with self.assertRaises(ValueError):
            check(d)
