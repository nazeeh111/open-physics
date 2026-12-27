"""Exact controls for the comparison, independent of the numerical search."""

import unittest
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from runpy import run_path

V = run_path(str(Path(__file__).with_name("check.py")))


@cache
def bell(x):
    # The referee and the selected qubit form one Bell pair. The other
    # qubit and an unused reference form a second one.
    selected, other = (2, 4) if x else (4, 2)
    return {0, 8 + selected, other + 1, 15}


def one(x, y, a, b, shift):
    """Unnormalized real pairing on one slot, in the computational basis."""
    result = 0
    for k in bell((y >> shift) & 1):
        coeff = 1
        for word, bit in ((b, 2), (a, 4)):
            for letter in reversed(word):
                p = (letter >> (2 * shift)) & 3
                # The conjugation on the referee cancels i times -i for Y.
                if p in (2, 3) and bool(k & 8) != bool(k & bit):
                    coeff = -coeff
                if p in (1, 2):
                    k ^= 8 + bit
        if k in bell((x >> shift) & 1):
            result += coeff
    return result


def moment(key):
    return Q(one(*key, 0) * one(*key, 1), 16)


def kernel(x, y):
    return Q(1, 2 ** ((x ^ y).bit_count()))


class Controls(unittest.TestCase):
    def test_pairs(self):
        for x in range(4):
            for y in range(4):
                self.assertEqual(moment((x, y, (), ())), kernel(x, y))

    def test_quantum_variation(self):
        # Use identity decoders. Each P_x g_j is kernel(x,j) g_x.
        # K_x is a scalar from a Bob flag. Only one column is needed.
        g = (7, -4, 3, 0)
        z = (-3, 5, 2, -6)
        j = (1, 3, 2, 1)
        t = (9, 0, -4, 1)
        X = range(4)
        block = (
            0,
            "bob",
            [(1, x, ()) for x in X],
            [(x, j[x], (), ()) for x in X],
            [[w] for w in g + z],
        )
        rows = [(x, (x, (), ())) for x in X]

        def cost(c, step):
            a = [z[x] * kernel(x, j[x]) - step[x] for x in X]
            local = sum(
                Q(9, 4) * (g[x] ** 2 + 2 * g[x] * a[x]) + c * a[x] ** 2 for x in X
            )
            joint = sum(
                (g[x] + a[x]) * (g[y] + a[y]) * kernel(x, y) for x in X for y in X
            )
            return local - joint

        E = V["E"]
        B, K = Q(V["B"], E), Q(V["K"], E)
        base = cost(B, (0,) * 4)
        self.assertNotEqual(cost(K, t), cost(K, [-w for w in t]))
        for step in (t, [-w for w in t], (0,) * 4):
            out = Counter()
            V["variations"](out, [block], [(rows, [[w] for w in step])])
            total = sum(v * moment(k) for k, v in out.items())
            self.assertEqual(total, 16 * E * (base - cost(K, step)))

    def test_left_trial(self):
        # The second-slot X and Y anticommute across the two players'
        # dressed words. This example was supplied by the independent review.
        key = (0, 1, (33,), (50,))
        self.assertEqual(moment(key) / 4, Q(1, 8))
        out = Counter()
        doc = {"eq": [(("trial", key, -1), 1)], "linear": [0] * 5}
        self.assertEqual(V["vlin"](out, doc, 0), 1)
        left = sum(n * moment(k) for k, n in out.items()) / (4 * 10**22)
        self.assertEqual(left, 16 * Q(9, 4) * Q(1, 8))
        unsigned = Counter()
        V["V"]["half"](unsigned, 1, 0, (33,), (50,), 1)
        self.assertEqual(sum(n * moment(k) for k, n in unsigned.items()) / 4, -left)

    def test_anchors(self):
        ok = V["ok"]
        self.assertTrue(ok((0, (), (49,)), 1, 0))
        self.assertTrue(ok((3, (5,), ()), 5, 3))
        self.assertTrue(ok((1, (), ()), 0, 1))
        self.assertFalse(ok((0, (1,), ()), 1, 0))
        self.assertFalse(ok((0, (), (49,)), 5, 0))
        self.assertFalse(ok((3, (5,), ()), 5, 0))
        self.assertFalse(ok((1, (), (49,)), 1, 1))
        bad = [(0, (0, (1,), ()))]
        with self.assertRaisesRegex(ValueError, "accepted correction"):
            V["variations"](
                Counter(), [(1, "bob", [(1, 0, (49,))], [], [[1]])], [(bad, [[2]])]
            )

    def test_wrong_data(self):
        with self.assertRaisesRegex(ValueError, "digest"):
            V["pinned"](V["HERE"] / "steps.json.gz", "0" * 64)
        with self.assertRaisesRegex(ValueError, "signed ledger"):
            V["finish"]({V["A0"]: 1}, 447470138039510, 7200)
        with self.assertRaisesRegex(ValueError, "nonnegative multiplier"):
            V["vlin"](Counter(), {"eq": [], "linear": [-1, 0, 0, 0, 0]}, V["K"] - 7200)

    def test_scale_and_endpoints(self):
        self.assertEqual(V["M"] * 10**8, 16 * V["E"] * V["D"] ** 2)
        for u, v in ((8, 3), (3, 8)):
            z = Counter({V["A0"]: u, V["A1"]: v, V["U"]: -7, V["MIX"]: 2})
            _, rr, n = V["totals"](z)
            self.assertEqual(rr, [0, 7, 0, 0, 2])
            self.assertEqual(
                n,
                min(
                    4 * u * a + 4 * v * (16 - a) - 7 * 16 - 4 * (16 - a) for a in (7, 8)
                ),
            )


if __name__ == "__main__":
    unittest.main()
