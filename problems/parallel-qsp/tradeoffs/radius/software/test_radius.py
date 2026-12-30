"""Replay and challenge the canonical allocation certificates.

Run python3 -BSO software/test_radius.py from the package root.
The independent table enumeration is in roots.py.
"""

import unittest
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from random import Random

from radius import solve
from radius_check import format_doc, read, verify

EXAMPLES = {
    "infeasible": (4, 8, 1, Q(1, 2)),
    "even": (4, 8, 1, Q(3, 4)),
    "exchange": (4, 8, 1, 1),
    "free": (4, 8, 1, 6),
    "huge": (10**128, 10**128, 10**128 // 2, Q(10**128, 4)),
}


def reference(x, y, p):
    """For 1 <= x/y <= 2, use -log(1-z), where z=1-y/x <= 1/2.

    At scale 2^p every truncated power is low by less than 2.
    Division and flooring cost less than one further unit per term.
    The tail after p terms costs at most one scaled unit.
    """
    z = x - y
    power = 1 << p
    s = 0
    for j in range(1, p + 1):
        power = power * z // x
        s += power // j
    return s, s + 3 * p + 1


def independent_log(q, M, p):
    """Return a higher precision enclosure of M log(2q)/(q-1)."""
    d = (2 * q).bit_length() - 1
    a, b = reference(2, 1, p)
    l, h = reference(2 * q, 1 << d, p)
    factor = Q(M, (q - 1) << p)
    return factor * (d * a + l), factor * (d * b + h)


class Tests(unittest.TestCase):
    def replay(self, data, bits):
        proof = solve(*data)
        report = verify(*data, read(format_doc(proof)), bits=bits)
        self.assertEqual(report["feasible"], bool(proof["rows"]))
        if report["feasible"]:
            log = report["log_K"]
            M = report["forced_count"]
            p = log["power"]
            a, b = independent_log(data[1], M, p + 80)
            self.assertLessEqual(Q(log["lower"], 1 << p), a)
            self.assertLessEqual(b, Q(log["upper"], 1 << p))
            self.assertLessEqual(log["upper"] - log["lower"], 1 << (p - bits))
            for key, power in (("K_exponent", 1), ("A_exponent", 2), ("range_exponent", 4)):
                self.assertEqual(Q(*report[key]), Q(M * power, data[1] - 1))
        return report

    def test_frozen(self):
        path = Path(__file__).resolve().parents[1] / "cases"
        for name, data in EXAMPLES.items():
            doc = read((path / (name + ".json")).read_text())
            self.assertEqual(doc, solve(*data))
            self.replay(data, 48)
        self.assertFalse(self.replay(EXAMPLES["infeasible"], 1)["feasible"])
        for name, M in (("even", 6), ("exchange", 5), ("free", 0)):
            self.assertEqual(self.replay(EXAMPLES[name], 48)["forced_count"], M)
        big = 10**128
        self.assertEqual(self.replay(EXAMPLES["huge"], 48)["forced_count"], big * big // 8)
        self.replay((3, 64, 1, 1), 4096)

    def test_log_ranges(self):
        rng = Random(6129)
        for j in range(200):
            k = rng.randrange(2, 2 ** rng.randrange(2, 160))
            q = rng.randrange(2, 2 ** rng.randrange(2, 160))
            r = rng.randrange(1, k)
            D = Q(rng.randrange(2 * k * q + 1), 2 * k)
            self.replay((k, q, r, D), [1, 8, 48, 112][j % 4])

    def test_grid_reduction(self):
        # Compare the single rounding in the introduction with every
        # admissible pair, just below and exactly at each possible jump.
        for k in range(2, 65):
            best_equal = best_unequal = 0
            for n in range(0, k + 1):
                for r in range((n + 1) // 2, n):
                    if 2 * r == n:
                        best_equal = max(best_equal, r)
                    else:
                        best_unequal = max(best_unequal, r * (k + n - 2 * r))
                for D in (2 - Q(2 * n + 1, 2 * k), 2 - Q(n + 1, k)):
                    m = max(0, min(k, -((-k * (2 - D)) // 1) - 1))
                    self.assertEqual(m, n)
                    self.assertEqual(m // 2, best_equal)
                    val = 0
                    if m >= 3:
                        r = max(m // 2 + 1, min(m - 1, round(Q(k + m, 4))))
                        val = r * (k + m - 2 * r)
                    self.assertEqual(val, best_unequal)
        # Finite-width curve in Figure 2, left. Values are exact.
        for D8, height64 in ((4, 32), (8, 28), (9, 24), (10, 21), (11, 18), (12, 16)):
            best = max(
                [16]
                + [
                    r * (8 - r + s)
                    for r in range(1, 8)
                    for s in range(1, r + 1)
                    if r + s <= 8 and r + s < 16 - D8
                ]
            )
            self.assertEqual(best, height64)
        # Right-hand curve G_4(d)/4.
        for step in range(129):
            d = Q(step, 128)
            best = max(r * (1 - Q(r, 4) - d) for r in range(3)) / 4
            self.assertEqual(best, max(0, Q(1, 4) - d / 2, Q(3, 16) - d / 4))

    def test_rejections(self):
        data = EXAMPLES["exchange"]
        good = solve(*data)
        for key, bad in [
            (["format"], "radius-2"),
            (["input", "k"], 5),
            (["input", "D"], [True, 1]),
            (["input", "q"], 8.0),
            (["rows", 0, "counts"], [False, 8, 0]),
            (["rows", 0, "counts"], [3, 4, 0]),
            (["rows", 0, "counts"], [4, 4, 0]),
            (["rows", 0, "counts"], [2, 6, 0]),
            (["rows", 0, "times"], True),
            (["rows", 0, "times"], 0),
            (["rows", 0, "times"], 2),
            (["rows", 0, "unused"], "claim"),
            (["rows"], []),
            (["rows"], solve(*EXAMPLES["even"])["rows"]),
            (["rows"], good["rows"] * 2),
        ]:
            doc = deepcopy(good)
            point = doc
            for item in key[:-1]:
                point = point[item]
            point[key[-1]] = bad
            with self.assertRaises(ValueError):
                verify(*data, doc)
        for raw in ('{"q":4,"q":4}', '{"q":4.0}', "[NaN]", "[Infinity]"):
            with self.assertRaises(ValueError):
                read(raw)
        claimed = solve(*EXAMPLES["infeasible"])
        claimed["rows"] = good["rows"]
        with self.assertRaises(ValueError):
            verify(*EXAMPLES["infeasible"], claimed)
        for b in (True, 0, 4097):
            with self.assertRaises(ValueError):
                verify(*data, good, bits=b)


if __name__ == "__main__":
    unittest.main()
