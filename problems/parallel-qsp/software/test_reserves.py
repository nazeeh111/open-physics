"""Independent inputs and rejected mutations for reserve and angular proposals."""
import copy
import unittest
from fractions import Fraction as Q
from pathlib import Path
from math import cos, pi

from algebra import isolate, mul, power
from angular import proposed, cell_signs, far_signs, walk
from cases import cheb
from extremal import bound
from lag_limit import check as check_limit
from profiles_check import check as profiles_check
from reserve import certify, seed_incumbent
from reserve_batch import instance
from verify import read, check

BASE = Path(__file__).resolve().parent.parent


class ReserveTests(unittest.TestCase):
    def test_limiting_constant(self):
        self.assertGreater(check_limit()[0], Q(36834, 10000))

    def test_six(self):
        folder = BASE/"reserves"
        p = read(folder/"six-types.json")
        cert = read(folder/"six-check.json")
        result = profiles_check(cert, p, 2, 56)
        self.assertTrue(result["exact"])
        self.assertGreater(result["squared"][0], Q("69.43218"))
        self.assertLess(result["squared"][1], Q("69.43219"))
        self.assertLess(max(bound(r, 6-r, 2)[0][1] for r in range(1, 4)),
                        Q("7.62175"))

    def test_binary_moments(self):
        z = {i: complex(.6+i*.0005, .00025*i*i) for i in range(8)}
        w = cell_signs(z)
        self.assertEqual(sum(w.values()), 0)
        self.assertEqual(set(w.values()), {-1, 1})
        radius = max(abs(v-z[0]) for v in z.values())
        for j in (1, 2, 3):
            value = sum(w[i]*(v-z[0])**j for i, v in z.items())
            self.assertLessEqual(abs(value), 2*(2*j+1)*radius**j)
        z.update({i+9: 0j for i in range(23)})
        p = far_signs(z)
        self.assertEqual((set(p), sum(p.values())), (set(z), 1))
        with self.assertRaises(ValueError):
            far_signs({2: 1+0j})

    def test_angular_walk(self):
        with self.assertRaises(ValueError):
            walk([1, 2], lambda t: 0.0, 1)
        for n in (1, 2, 3, 10, 51, 90):
            z = [complex(cos(pi*(i+.5)/n), .0 if i % 3 else .23) for i in range(n)]
            for h in (None, .05, 2):
                a, b = proposed(z, h)
                self.assertEqual(len(a), (n+1)//2)
                self.assertEqual(sorted(a+b), list(range(n)))

    def test_degeneracy(self):
        examples = ([1], [0, 0, 1], power([1, 0, 1], 5),
                    power([-1, 0, 1], 4), mul(power([1, 0, 1], 3), [1, 1, 1]))
        for p in examples:
            _, _, report = certify(p, isolate(p, 128), 28)
            self.assertGreaterEqual(report["achieved_squared"][0], 1)

    def test_interleaved_band(self):
        # A dense real sublist with unrelated non-real heights, both parities.
        for n in (6, 7):
            p = mul(power(cheb(n), 2), mul([5, 2, 1], power([1, 0, 4], 2)))
            doc, _, r = certify(p, isolate(p, 128), 28)
            self.assertEqual(check(doc, p, 2), r)
            self.assertIn("cutoff", r["baselines"])
            self.assertLessEqual(r["achieved_squared"][1], r["baselines"]["cutoff"][1])

    def test_first_and_resumed_search(self):
        from solve import create, advance, resume
        from tempfile import TemporaryDirectory
        poly, _ = instance(("cos", 16, 2, 4))
        rec, data = create(poly, 2, sample=16)
        previous = data.score(rec["job"]["best"]["bins"])
        seed_incumbent(rec, data)
        self.assertLessEqual(data.score(rec["job"]["best"]["bins"]), previous)
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"out.json"
            self.assertEqual(advance(rec, data, path, 17)["status"], "partial")
            rec, data, _ = resume(path, poly, 2)
            with self.assertRaises(ValueError):
                seed_incumbent(rec, data)
            advance(rec, data, path, None)
            report = check(read(path), poly, 2, complete=True)
            self.assertTrue(report["winner_proved"])
            self.assertLess(report["optimal_squared"][1], Q("1.3592"))

    def test_malformed(self):
        case = ("sin", 11, 2, 2)
        p, _ = instance(case)
        src = read(BASE/"reserves"/"sin-11-2-2.json")["feasible"]
        b = check(src, p, 2)
        self.assertLess(b["achieved_squared"][1], Q(123, 100))
        for edit in (
                lambda c: c["job"]["best"]["bins"][0].pop(),
                lambda c: c["job"]["baselines"]["reserved"]["norms"][0].__setitem__(1, 0),
                lambda c: c["job"]["baselines"]["angles"]["norms"][1].__setitem__(0, 0),
                lambda c: c["polynomial"].__setitem__(1, "1/19")):
            bad = copy.deepcopy(src)
            edit(bad)
            with self.assertRaises(ValueError):
                check(bad, p, 2)


if __name__ == "__main__":
    unittest.main()
