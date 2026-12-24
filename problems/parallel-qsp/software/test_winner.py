"""Cases with genuine ties, an independent rational cost and stalled budgets."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from algebra import isolate, mul, power
from verify import check, rational_roots, read, separation_gap
from winner import refine


def with_roots(roots):
    p = [1]
    for x in roots:
        p = mul(p, [-x, 1])
    return power(p, 2)


def price(a, b):
    return max(abs((1-a)*(1-b)), abs((1+a)*(1+b)),
               Q((a-b)**2, 4) if -2 <= a+b <= 2 else 0)


class WinnerProofs(unittest.TestCase):
    def test_tie(self):
        for r, value, required in [([-1, Q(-3, 5), 1], Q(8, 5), 31),
                                   ([-1, Q(-3, 5), Q(-2, 5), 1], Q(56, 25), 41)]:
            prices = []
            for i, j in combinations(range(len(r)), 2):
                if len(r) == 4 and i != 0:
                    continue
                rest = [t for h, t in enumerate(r) if h not in (i, j)]
                prices.append(price(r[i], r[j]) *
                              (price(*rest) if len(rest) == 2 else (1+abs(rest[0]))))
            self.assertEqual((min(prices), prices.count(value)), (value, 2))
            p = with_roots(r)
            with TemporaryDirectory() as folder:
                path = Path(folder)/"proof.json"
                gap, pending = refine(p, 2, path, nodes=1, sample=4)
                self.assertEqual(pending["status"], "partial")
                gap, pending = refine(p, 2, path, ceiling=required-1, nodes=-1,
                                      continuing=True, sample=4)
                self.assertFalse(pending["winner_proved"])
                self.assertEqual(pending["status"], "covered")
                gap, result = refine(p, 2, path, nodes=-1, continuing=True, sample=4)
                self.assertEqual(gap, required)
                self.assertTrue(result["by_separation"] and result["winner_proved"])
                self.assertEqual(result, check(read(path), p, 2, True))
                a, b = result["amplitude"]
                self.assertLessEqual(a, value**2)
                self.assertGreaterEqual(b, value**2)
                with self.assertRaises(ValueError):
                    refine(p, 3, path, continuing=True)
                with self.assertRaises(ValueError):
                    refine(p, 2, path, continuing=False)
                self.assertEqual(refine(p, 2, path, continuing=True), (gap, result))

    def test_large_witness_roundtrip(self):
        # The coefficients fit the standard 4,300-digit limit, while
        # a scaled witness needs more than 4,300 digits.
        a = 1 << 14250
        p = [0, 0, 0, 0, Q(a, a+1), 0, Q(1, a+1)]
        with TemporaryDirectory() as folder:
            path = Path(folder)/"proof.json"
            _, result = refine(p, 2, path, sample=3)
            self.assertTrue(result["winner_proved"])
            self.assertIn("$pqsp_hex", path.read_text())
            self.assertEqual(result, check(read(path), p, 2, True))
            self.assertEqual(result["optimal_squared"], (1, 1))
            for raw in ('{"$pqsp_hex":"0xff"}', '{"$pqsp_hex":"0xff","k":1}',
                        '{"$pqsp_hex":["0xffff"]}'):
                path.write_text(raw)
                with self.assertRaises(ValueError):
                    read(path)

    def test_general_height(self):
        for p, bound in ((power([-2, 0, 1], 4), 3), (power([1, 0, 1], 4), 2)):
            obj = isolate(p)
            self.assertIsNone(rational_roots(obj["layers"], 1 << obj["bits"]))
            # Degree-two layer, d=4. A=1, L=3 or 2, J=24, N=2*3^4.
            width = 2*bound*24
            expected = 162*(1+8*(width-1).bit_length())
            self.assertEqual(separation_gap(obj, 4, 2), expected)
            self.assertEqual(separation_gap(obj, 4, 1), 0)
            self.assertEqual(separation_gap(obj, 4, 5), 0)

    def test_exact_rational_detection(self):
        r = [-3, Q(-1, 3), Q(-1, 3), Q(1, 7)]
        obj = isolate(with_roots(r))
        got = rational_roots(obj["layers"], 1 << obj["bits"])
        self.assertEqual(sorted(got), sorted(set(r)))
        obj["layers"][0]["centers"][0][0] += 10
        self.assertIsNone(rational_roots(obj["layers"], 1 << obj["bits"]))


if __name__ == "__main__":
    unittest.main()
