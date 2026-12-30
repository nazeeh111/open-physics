"""Comparison with original small dense recipes and malformed-proof tests."""

from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

import basis
import comb
import comb_check
from algebra import add, mul, power, scale
from cases import cheb
from comb_bound import U, at
from comb_check import check, check_mixed, parameters, target, trials, verify_words
from solve import save


class CombTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = comb.solve(8, 32)

    def test_existing_dense_methods(self):
        m, p = 8, 32
        P = mul(
            power([1, 0, Q(-1, 2)], 2 * p),
            scale(add([1], scale(power(cheb(m), 2), 4)), Q(1, 5)),
        )
        Z = 5 * 8 ** (2 * p)
        self.assertEqual(basis.laurent(P), [Q(x, Z) for x in target(m, p)])
        for method, full in (("signed", basis.reflect), ("appendix", basis.appendix)):
            terms = comb.schedules(m, p)[method]
            self.assertEqual({k: Q(v, Z) for k, v in terms.items()}, full(P, 2))
            self.assertEqual(max(basis.makespan(w, 2) for w in terms), 36)
        self.assertEqual(check(self.doc)["signed"], 2 - Q(1, 4**32))

    def test_boundary(self):
        d = target(8, 32)
        b = 36
        a = comb.schedules(8, 32)
        odd = a["serial"]
        self.assertEqual(odd[b - 1,], d[b // 2 - 1])
        self.assertNotEqual(d[b // 2], 0)
        check_mixed(odd, a["parallel"], d, b)
        odd[b - 1,] += d[b // 2]
        with self.assertRaisesRegex(ValueError, "overlap"):
            check_mixed(odd, a["parallel"], d, b)

    def test_full_output(self):
        doc = self.doc
        terms = comb.emit(doc)
        info = check(doc, (8, 32), terms)
        self.assertEqual(trials(info["signed"]), 295120)
        for k in ("serial", "parallel", "signed", "appendix"):
            z = deepcopy(terms)
            z["terms"][k][0][1] += 1
            with self.assertRaisesRegex(ValueError, "term mismatch"):
                check(doc, (8, 32), z)
        terms["serial_bound"][0] -= 1
        with self.assertRaisesRegex(ValueError, "serial bound"):
            check(doc, (8, 32), terms)

    def test_lift(self):
        for pair, goal in [
            ((4, 32), 309),
            ((8, 32), 214),
            ((16, 64), 51),
            ((24, 96), 61),
        ]:
            doc = comb.solve(*pair)
            h = check(doc, pair, comb.emit(doc))
            self.assertEqual((trials(h["mix_lower"]), trials(h["mix"])), (goal, goal))
            self.assertEqual(h["split"][1] == 1, pair[1] == 32)
            doc["tight"][1] //= 2
            with self.assertRaises(ValueError):
                check(doc)

    def test_scale_triggers(self):
        doc = comb.solve(8, 72)
        self.assertIn("tight", doc)
        c = check(doc, (8, 72))
        for k in ("mix_lower", "mix"):
            self.assertEqual(-(-(11805 * 72 * c[k] ** 2) // 1), 1260)

    def test_required_terms(self):
        with TemporaryDirectory() as d:
            cert = str(Path(d) / "proof.json")
            path = str(Path(d) / "terms.json")
            save(self.doc, cert)
            save(comb.emit(self.doc), path)
            first = ["comb_check", cert, "8", "32"]
            for rest in ([], ["--terms", path]):
                with redirect_stdout(StringIO()), patch("sys.argv", first + rest):
                    comb_check.main()
            with patch("sys.argv", first + ["--terms", ""]), self.assertRaises(OSError):
                comb_check.main()
            save(None, path)
            with (
                patch("sys.argv", first + ["--terms", path]),
                self.assertRaises(ValueError),
            ):
                comb_check.main()

    def test_rejections(self):
        for field, value in (
            ("m", 4),
            ("p", False),
            ("direct", [13, 19]),
            ("schedules", {}),
        ):
            with self.assertRaises(ValueError):
                check({**self.doc, field: value})
        with self.assertRaises(ValueError):
            check(self.doc, (8, 34))
        with self.assertRaises(ValueError):
            verify_words({(1, 2, 3): 1}, 3, [0] * 7)
        for m, p in ((0, 32), (4, 30), (4, 33), (4, 32.0), (5, 100), (12, 38)):
            with self.assertRaises(ValueError):
                parameters(m, p)

    def test_continuous_cover(self):
        # At zero the normalized square is one, but the true maximum
        # lies near another crest. A witness plus a tiny slack is insufficient.
        large = comb.solve(32, 128)
        info = check(large)
        self.assertGreater(info["split"][0], 5)
        self.assertEqual(trials(info["S"][0]), trials(info["mix"]))
        large["norms"]["witness"][1] = 0
        large["norms"]["ceilings"][1] = (1 << 42) + 512
        with self.assertRaisesRegex(ValueError, "invalid maximum"):
            check(large)

    def test_node_values(self):
        # Use an unrelated recurrence at a rational dyadic point.
        x = Q(3, 16)
        for m in (4, 8, 12, 16, 20, 24, 28, 32, 36):
            y, z = Q(1), x
            for _ in range(m):
                y, z = z, 2 * x * z - y
            exact = x * (1 - x * x / 2) ** 288 * (1 + 4 * y * y) / 5
            lo, hi = at(m, 144, 3 * U // 16)[0]
            self.assertLessEqual(lo, exact * U)
            self.assertLessEqual(exact * U, hi)
