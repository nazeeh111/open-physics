"""Exact regressions. NumPy is unnecessary for the saved certificates."""

import json
import random
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path

from example_replay import positive, replay
from geometry import frontier, inside, passes
from model import Model, tables
from proof import failure, matrix, pivot_test, verify
from sharp import direct

HERE = Path(__file__).resolve().parent
BOTH = (Q(1, 8),) * 2


def read(name):
    return json.loads((HERE / (name + ".json")).read_text(encoding="utf-8"))


def rotated(a, b):
    scale = a * a + b * b
    root = isqrt(scale)
    if root * root != scale:
        raise ValueError("use a Pythagorean pair")
    rows = [[root, 0, 0, 0], [0, root, 0, 0], [0, 0, a, -b], [0, 0, b, a]]
    return {
        "alice": {
            "00": {"route": [0, 1, 2, 3]},
            "01": {"scale": scale, "kraus": [rows]},
            "10": {"route": [0, 1, 2, 3]},
        }
    }


def conjugate(z):
    """Apply the input phase diag(1,i) to all three channels."""

    def mul_i(x):
        return [0, x] if type(x) is int else [-x[1], x[0]]

    z = deepcopy(z)
    for q, g in z["alice"].items():
        if "route" in g:
            r = g["route"]
            ks = [
                [[int(4 * e + y == j) for j in r] for y in range(4)]
                for e in range(1 + max(r) // 4)
            ]
            g = {"scale": 1, "kraus": ks}
            z["alice"][q] = g
        for k in g["kraus"]:
            for row in k:
                row[1] = mul_i(row[1])
    return z


class Test(unittest.TestCase):
    def test_direct(self):
        x = tables(read("plane"), "alice")
        self.assertEqual(direct(x, (1, 1))[0], "yes")
        self.assertEqual(direct(x, BOTH)[0], "no")
        self.assertEqual(direct(x, (1, Q(1, 8)))[0], "yes")
        self.assertEqual(direct(tables(read("incompatible"), "alice"), (1, 1))[0], "no")
        self.assertEqual(
            direct(tables(conjugate(read("incompatible")), "alice"), (1, 1))[0], "no"
        )
        for a, b in [(3, 4), (4, 3), (5, 12), (12, 5), (8, 15), (15, 8), (0, 1), (1, 0)]:
            x = tables(rotated(a, b), "alice")
            u = Q(a * a - b * b, a * a + b * b)
            self.assertEqual(direct(x, BOTH)[0], "yes" if u == 1 or u <= Q(1, 8) else "no")
            self.assertEqual(direct(x, (u, 1))[0], "yes")
            if -1 < u < 1:
                self.assertEqual(direct(x, (u - Q(1, 100000), 1))[0], "no")

    def test_certificates(self):
        for name, cuts in (("plane", (Q(1, 8), 1)), ("incompatible", (1, 1))):
            m = Model(tables(read(name), "alice"), cuts)
            proof = read(name + "-bounds")["certificate"]
            self.assertEqual(verify(m, proof), replay(name == "plane"))
            self.assertLess(verify(m, proof)[1], 1)

    def test_wrong_claims(self):
        m = Model(tables(read("plane"), "alice"), (Q(1, 8), 1))
        for tag in [
            "scale",
            "affine",
            "too_high",
            "zero",
            "column",
            "field",
            "float",
            "count",
            "short",
        ]:
            p = read("plane-bounds")["certificate"]
            if tag == "scale":
                p["scale"] = 0
            if tag == "affine":
                p["point"][0] += 1
            if tag == "too_high":
                p["point"][1] = p["scale"] + 1
            if tag == "zero":
                for a in p["squares"]:
                    for row in a:
                        row[:] = [0] * len(row)
            if tag == "column":
                p["squares"][-1][0].append(0)
            if tag == "field":
                p["extra"] = 1
            if tag == "float":
                p["squares"][0][0][0] = 1.0
            if tag == "count":
                p["squares"].pop()
            if tag == "short":
                p["point"].pop()
            with self.assertRaises(ValueError, msg=tag):
                verify(m, p)

    def test_projected_margins(self):
        # Check the order of both axes directly on a nonsymmetric routing.
        obj = {"bob": {"11": {"route": [1, 2]}, "10": {"route": [2, 1]}, "01": {"route": [0, 1]}}}
        n, ep, mix = tables(obj, "bob")
        self.assertEqual(n, 2)
        self.assertEqual(ep, [{}, {(0, 0): (1, 0)}, {(1, 1): (1, 0)}, {}])
        self.assertEqual(mix[0][1], {(0, 0): (1, 0)})
        self.assertEqual(mix[0][2], {})
        self.assertEqual(mix[1][2], {(0, 1): (1, 0)})

    def test_noise(self):
        for z in [read("plane"), conjugate(read("plane")), read("incompatible")]:
            for cuts in product([-1, Q(-1, 2), Q(1, 8), 1], repeat=2):
                m = Model(tables(z, "alice"), cuts)
                self.assertIsNone(failure(m, m.center))
                for name, block in zip(m.names, m.blocks):
                    if name.startswith("joint "):
                        g = matrix(block, m.center)
                        self.assertTrue(
                            all(
                                x == Q(int(i == j), 16)
                                for i, row in enumerate(g)
                                for j, x in enumerate(row)
                            )
                        )

    def test_realification(self):
        data = tables(conjugate(read("plane")), "alice")
        c = data[2][0][2]
        self.assertEqual(c[0, 1], (0, Q(3, 10)))
        self.assertEqual(c[1, 0], (0, -Q(3, 10)))
        m = Model(data, (Q(1, 8), 1))
        self.assertTrue(m.complex)
        v = m.center.copy()
        v[1] = Q(1)
        g = matrix(m.blocks[m.names.index("wire 1, xuv")], v)
        self.assertEqual(g[2][6 + 5], -Q(3, 10))
        self.assertEqual(g[6 + 2][5], Q(3, 10))
        self.assertEqual(g[2][4], Q(2, 5))

    def test_tradeoff(self):
        h = Q(1, 8)
        self.assertEqual(frontier(1, Q(0)), (0, 0))
        self.assertEqual(frontier(h, Q(0)), (64585653306, 64585653307))
        self.assertTrue(passes(Q(2, 100), Q(2, 100), h))
        self.assertFalse(passes(Q(1, 100), Q(1, 100), h))
        for cut in [-1, Q(-9, 31), Q(1, 8), Q(999, 1000), 1]:
            for i in range(9):
                e = Q(i, 8)
                lo, hi = frontier(cut, e)
                self.assertTrue(passes(e, Q(hi, 10**12), cut))
                if hi:
                    self.assertFalse(passes(e, Q(lo, 10**12), cut))
        # Rational equality at h=-527/625, for which cos(half gap)=4/5.
        cut = 2 * Q(7, 25) ** 2 - 1
        self.assertTrue(passes(0, Q(1, 5), cut))
        self.assertFalse(passes(0, Q(1, 5) - Q(1, 10**25), cut))

    def test_hull(self):
        for h in (-1, Q(-3, 4), Q(1, 8), 1):
            for a, b in ((1, 0), (0, 1), (Q(3, 5), Q(4, 5)), (Q(4, 5), Q(3, 5))):
                self.assertTrue(inside((a, b), (a, b), h))
                self.assertTrue(inside((a, b), (-b, a), h))
                self.assertTrue(inside((0, 0), (a, b), h))
                self.assertEqual(inside((1, 0), (a, b), h), b == 0 or 2 * a * a - 1 <= h)
        for v, expected in [(Q("0.993590879276634"), True), (Q("0.993590879276635"), False)]:
            self.assertEqual(inside((v, 0), (v * 4 / 5, v * 3 / 5), Q(1, 8)), expected)
        self.assertFalse(inside((2, 0), (0, 0), 1))
        # A complex input basis change hides the obstruction from the real X coordinate.
        self.assertEqual(direct(tables(conjugate(read("plane")), "alice"), BOTH)[0], "no")

    def test_psd(self):
        rng = random.Random(7291)
        for n in range(1, 8):
            for _ in range(8):
                a = [
                    [Q(rng.randint(-6, 6), rng.randint(1, 7)) for j in range(n)] for i in range(n)
                ]
                b = [[a[i][j] + a[j][i] for j in range(n)] for i in range(n)]
                g = [[sum(x * y for x, y in zip(u, v)) for v in a] for u in a]
                self.assertEqual(pivot_test(b), positive(b))
                self.assertTrue(pivot_test(g))
                self.assertTrue(positive(g))
        self.assertFalse(pivot_test([[0, 1], [1, 4]]))
        self.assertTrue(pivot_test([[4, 2, 2], [2, 1, 1], [2, 1, 7]]))

    def test_rational_boundary(self):
        # Independent equality test. Choose cos(m/2)=24/25.
        r = Q(24, 25)
        c = 2 * r * r - 1
        h = 2 * (2 * c * c - 1) ** 2 - 1
        self.assertTrue(passes(1 - r, 1 - r, h))
        self.assertFalse(passes(1 - r, 1 - r, h - Q(1, 10**40)))
        self.assertTrue(passes(1 - r, 1 - r, h + Q(1, 10**40)))
        s = Q(7, 25)
        for change, ok in [(-1, False), (0, True), (1, True)]:
            self.assertEqual(inside((r, 0), (r * c, 2 * r * r * s), h + Q(change, 10**40)), ok)

    def test_one_dimensional(self):
        a = {"scale": 2, "kraus": [[[1], [0], [[0, 1]], [0]]]}
        z = {"alice": {"00": a, "01": a, "10": a}}
        data = tables(z, "alice")
        self.assertEqual(direct(data, (-1, -1))[0], "yes")
        self.assertIsNone(failure(Model(data, BOTH), Model(data, BOTH).center))


if __name__ == "__main__":
    unittest.main(verbosity=2)
