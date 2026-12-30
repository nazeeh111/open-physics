"""Small direct arithmetic checks and rejection tests for the cosine filters."""

from copy import deepcopy
from fractions import Fraction as Q
from math import isqrt
from unittest import TestCase

from circle_check import U, abscissae, transform
from tone import solve
from tone_check import B, G, W, Z, check, diff, filter_coefficients, response


class TestTone(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = solve(128)

    def test_transform(self):
        # cos(2*pi/8)=sqrt(1/2). Its multiples use no floating-point reference.
        a = [(i % 9 - 4) * U for i in range(128)]
        f, e = transform(a)
        root = isqrt(U * U // 2)
        values = [U, root, 0, -root, -U, -root, 0, root]
        for j in range(8):
            v = sum((a[i] // U) * values[(i * j) % 8] for i in range(len(a)))
            self.assertLessEqual(abs(f[16 * j] - v), e + 4 * len(a))
        self.assertEqual(f[0], sum(a))
        l, h = list(abscissae(128))[16]
        self.assertLess(l, root)
        self.assertGreater(h, root)
        with self.assertRaises(ValueError):
            transform([0] * 72)
        with self.assertRaises(ValueError):
            transform([5 * U] * 64)

    def test_dense_series(self):
        f, e = filter_coefficients(128, self.doc["even"])
        self.assertLessEqual(e * G, 2 * B)
        d, z = response(f)
        self.assertEqual(len(d) - 1, 2 * (len(f) - 1))
        for x in (Q(-1), Q(0), Q(1, 2), Q(3, 4), Q(11, 13)):
            t = [1, x]
            for _ in range(2 * len(d)):
                t.append(2 * x * t[-1] - t[-2])
            v = sum(v * t[2 * j] for j, v in enumerate(self.doc["even"])) / B
            w = sum(v * t[j] for j, v in enumerate(f)) / Z
            self.assertEqual(w, (1 - x * x / G) * v)
            full = (d[0] + 2 * sum(d[j] * t[2 * j] for j in range(1, len(d)))) / z
            self.assertEqual(full, w**4)

    def test_cheb_derivative_and_packing(self):
        self.assertEqual(diff([1, 2, 3, 4, 5]), [14, 52, 24, 40, 0])
        for a in ([1, 0, -2], [0, 0, 1, 0, -1], [3, 0, -7, 0, -4, 0, 7]):
            d, z = response(a)
            self.assertEqual(z, (2 * Z) ** 4)
            b = a[::2]
            p = list(reversed(b[1:])) + [2 * b[0]] + b[1:]
            u = [1]
            for _ in range(4):
                v = [0] * (len(u) + len(p) - 1)
                for i, x in enumerate(u):
                    for j, y in enumerate(p):
                        v[i + j] += x * y
                u = v
            self.assertEqual(d, u[len(u) // 2 :])

    def test_bias_and_resource(self):
        row = check(self.doc, 128)
        self.assertGreater(row["standard"][0], 1)
        self.assertLessEqual(row["bias"], Q(2, 10**6))
        self.assertLessEqual(row["relaxed"][0], row["fold"][0])
        self.assertEqual(row["b"], 182)
        with self.assertRaises(ValueError):
            check(self.doc, 129)

    def test_false_documents(self):
        for key, value in [
            ("grid", 2048),
            ("grid", True),
            ("grid", 4095),
            ("frequency", False),
            ("duals", []),
        ]:
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                check({**self.doc, key: value}, 128, False)
        d = deepcopy(self.doc)
        d["even"][0] += 1
        with self.assertRaisesRegex(ValueError, "constant at zero"):
            check(d, 128, False)
        d["even"][1] += 1
        d["even"][0] += B
        d["even"][1] += B
        with self.assertRaisesRegex(ValueError, "residual"):
            check(d, 128, False)
        for values in (
            [0] * 1024,
            [W] * 1024,
            [5 * W, -5 * W] + [0] * 1022,
            [False] * 1024,
        ):
            d = deepcopy(self.doc)
            d["duals"][0] = values
            with self.assertRaises(ValueError):
                check(d, 128, False)

    def test_sum_free_band(self):
        for b in (2, 4, 6, 8, 18):
            n = 1 << (12 * b).bit_length()
            for s in (b, 2 * b):
                band = {i % (n // 2) for j in range(s // 2 + 1, s + 1) for i in (j, -j)}
                self.assertFalse(
                    any((x + y) % (n // 2) in band for x in band for y in band)
                )
