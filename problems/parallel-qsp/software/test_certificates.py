import copy
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from algebra import add, mul, power
from basis import certificate
from basis_check import verify_lp
from cases import cheb
from construct import construct
from cover import search as cover_search
from extremal import bound, deviations
from pool import certify
from replay import check_case
from search import run
from solve import advance, create, resume, save
from verify import check, read

HERE = Path(__file__).resolve().parent


class Certificates(unittest.TestCase):
    def solve(self, p, k=2):
        rec, data = create(p, k, sample=12)
        run(data, rec["job"])
        return check(rec, p, k, True)

    def test_domain(self):
        for p in ([0], [-1], [0, 1], [1, 0, -1], [-1, 0, 1]):
            with self.assertRaises(ValueError):
                create(p, 2)
        self.assertEqual(self.solve([3], 3)["unnormalized"], (3, 3))
        for p in ([0, 0, 1], [1, 0, 1], power([1, 2, 1], 4)):
            result = self.solve(p, 7)
            self.assertEqual(result["status"], "universal")
        self.assertEqual(self.solve([2, 0, 1], 1)["optimal_squared"][0], 1)

    def test_wide_root_mesh(self):
        v = 2**1200
        for p, bits in [([Q(1, v+1), 0, Q(v, v+1)], 128), ([0, 0, 1], 1024)]:
            rec, data = create(p, 2, bits=bits)
            run(data, rec["job"])
            self.assertGreaterEqual(rec["roots"]["bits"], 1024)
            self.assertTrue(check(rec, p, 2, True)["winner_proved"])

    def test_zero_depth_basis(self):
        for f in [1, -2, 0, Q(5, 7)]:
            for weighted in [True, False]:
                proof = certificate([f], 2, 0, weighted)
                t = abs(f)**(2 if weighted else 1)
                self.assertEqual(verify_lp([f], 2, 0, weighted, proof), ((t, t), 0, 1))

    def test_input_integrity(self):
        for item in ["101", {"2": [], "0": [], "1": []}, [], True]:
            with self.assertRaisesRegex(ValueError, "nonempty array"):
                create(item, 2)
        rec, _ = create([1], 2, sample=1)
        for x in [True, 1.0, "1.00000000000000001"]:
            with self.assertRaises(ValueError):
                check(rec, [x], 2)
        with TemporaryDirectory() as temp:
            f = Path(temp)/"dec.json"
            for text in ["null", "[1.00000000000000001]", "[Infinity]", '{"x":1,"x":2}']:
                f.write_text(text)
                with self.assertRaises(ValueError):
                    read(f)

    def test_multiplicities_and_cayley(self):
        p = mul(power([0, 1], 4), mul(power([1, 0, 1], 2), power([-1, 1], 6)))
        rec, data = create(p, 2, sample=5)
        self.assertEqual(data.n, 7)
        self.assertEqual(sorted(map(len, construct(data, 2, True))), [3, 4])
        self.assertEqual(check(rec)["degree"], 14)
        for k in (2, 4):
            report = self.solve(power(cheb(4), 8), k)
            self.assertLess(report["baselines"]["tree"][1], 1+Q(1, 10**9))

    def test_tiny_nonreal_pair(self):
        p = [Q(1, 2**180), 0, 1]
        result = self.solve(p)
        self.assertLessEqual(result["unnormalized"][0], 1+p[0])
        self.assertGreaterEqual(result["unnormalized"][1], 1+p[0])

    def test_slack(self):
        p = power(cheb(4), 2)
        rec, data = create(p, 3, sample=10)
        run(data, rec["job"])
        result = check(rec, p, 3, True)
        self.assertEqual(sorted(map(len, rec["job"]["best"]["bins"])), [0, 2, 2])
        self.assertGreater(result["optimal_squared"][0], Q(3397, 100))
        self.assertLess(result["optimal_squared"][1], Q(33971, 1000))
        self.assertEqual(deviations(5, 5, 3), (0, ((1, 1), (2, 2), (2, 2))))
        self.assertEqual(self.solve(power([-1, 0, 1], 10), 3)["status"], "universal")

    def test_resume_and_mutations(self):
        p = add(power([1, 0, -1], 6), [1])
        rec, data = create(p, 2, sample=16)
        with TemporaryDirectory() as temp:
            path = Path(temp)/"checkpoint"
            self.assertEqual(advance(rec, data, path, 2)["status"], "partial")
            with self.assertRaises(ValueError):
                check(read(path), complete=True)
            saved, checked, _ = resume(path, p, 2)
            done = advance(saved, checked, path, None)
            self.assertEqual(done["status"], "covered")
            with self.assertRaises(ValueError):
                resume(path, p, 3)
            uninterrupted, dom = create(p, 2, sample=16)
            run(dom, uninterrupted["job"])
            self.assertEqual(saved, uninterrupted)
        for mutate in (
                lambda v: v["job"]["best"]["bins"][0].clear(),
                lambda v: v["job"]["best"]["norms"][0].__setitem__(1, 1),
                lambda v: v["job"]["whole"].__setitem__(2, 1 << 180),
                lambda v: v["job"]["actions"].__setitem__(0, -2),
                lambda v: v["roots"]["layers"][0]["centers"][0].__setitem__(1, 0),
                lambda v: v["roots"]["layers"][0]["coef"].__setitem__(1, 1)):
            bad = copy.deepcopy(saved)
            mutate(bad)
            with self.assertRaises(ValueError):
                check(bad, p, 2, True)

    def test_grid_does_not_certify_upper(self):
        p = power([Q(8, 9), Q(2, 3), -1], 2)
        rec, data = create(p, 2, sample=6)
        lo, hi = check(rec)["unnormalized"]
        # The other endpoint is below the interior maximum at x=1/3.
        self.assertLessEqual(lo, 1)
        self.assertGreaterEqual(hi, 1)
        rec["job"]["whole"][:2] = [data.S-1, data.S-1]
        with self.assertRaises(ValueError):
            check(rec)

    def test_small_cover(self):
        p = power(cheb(2), 4)
        rec, data = create(p, 2, sample=7)
        self.assertTrue(cover_search(data, rec["job"]))
        self.assertEqual(check(rec, p, 2, True)["status"], "subset-cover")
        p2 = add(power([1, 0, -1], 4), [1])
        r, _ = create(p2, 2, sample=3)
        r["job"]["cover"] = [0]
        with self.assertRaisesRegex(ValueError, "insufficient cover"):
            check(r)

    def test_dual_and_pool(self):
        p = power(cheb(4), 2)
        proof = certificate(p, 2, 2, False)
        self.assertEqual(verify_lp(p, 2, 2, False, proof)[0], (9, 9))
        proof["dual"][0] = "2"
        with self.assertRaises(ValueError):
            verify_lp(p, 2, 2, False, proof)
        rec, data = create(p, 2, sample=10)
        certify(data, rec["job"])
        check(rec)
        rec["job"]["pool"]["choices"].pop()
        with self.assertRaisesRegex(ValueError, "wrong pool"):
            check(rec)

    def test_named_proposals(self):
        case = ("pair", 8, 2, 0)
        name = "pair-8-2-0"
        source = HERE.parent/"results"
        with TemporaryDirectory() as temp:
            root = Path(temp)
            d, lp = name+".json", name+".lp.json"
            direct, pricing = read(source/d), read(source/lp)
            save(direct, root/d)
            changed = copy.deepcopy(pricing)
            changed["appendix"] = pricing["4-0"]["coefficients"]
            save(changed, root/lp)
            with self.assertRaisesRegex(ValueError, "Appendix"):
                check_case(root, case)
            save(pricing, root/lp)
            direct["job"]["baselines"]["sorted"] = direct["job"]["baselines"]["stride"]
            save(direct, root/d)
            with self.assertRaisesRegex(ValueError, "label mismatch"):
                check_case(root, case)
            direct["job"]["gap"] = 1
            save(direct, root/d)
            with self.assertRaisesRegex(ValueError, "tolerance mismatch"):
                check_case(root, case)

    def test_against_exhaustive(self):
        for p, k in [(power(cheb(4), 2), 3),
                     (mul([1, 1, 1], power([1, 0, 1], 4)), 2),
                     (mul(power([3, 2], 2), power([1, -1, 2], 4)), 3)]:
            rec, data = create(p, k, sample=8)
            cap = (data.n+k-1)//k
            run(data, rec["job"])
            report = check(rec, p, k, True)
            all_costs = []
            for assignment in product(range(k), repeat=data.n):
                if max(assignment.count(j) for j in range(k)) > cap:
                    continue
                groups = [tuple(i for i, y in enumerate(assignment) if j == y)
                          for j in range(k)]
                all_costs.append((prod(data.norm(g).lo for g in groups), data.score(groups)))
            # Two exact minimizers can have different outward-rounded upper endpoints.
            low = min(lo for lo, hi in all_costs)
            high = min(hi for lo, hi in all_costs)
            witness = data.score(rec["job"]["best"]["bins"])
            self.assertLessEqual(high, witness)
            self.assertLessEqual(witness*2**34, low*(2**34+1))
            whole = rec["job"]["whole"]
            self.assertLessEqual(report["optimal_squared"][0], Q(high, whole[0]*data.S**(k-1)))
            self.assertGreaterEqual(report["optimal_squared"][1], Q(low, whole[1]*data.S**(k-1)))
            self.assertLessEqual(report["optimal_squared"][0],
                                 report["achieved_squared"][1])

    def test_extremum(self):
        (lo, hi), _ = bound(1, 1, 2, 24)
        self.assertLessEqual((lo-3)**2, 8)
        self.assertGreaterEqual((hi-3)**2, 8)
        for n in range(2, 10):
            for r in range(1, n):
                s = n-r
                for k in range(2, n+2):
                    a, bins = deviations(r, s, k)
                    self.assertEqual(sum(u for u, _ in bins), r)
                    self.assertEqual(sum(v for _, v in bins), s)
                    self.assertEqual(sum(abs(s*u-r*v) for u, v in bins), 2*a)
                    self.assertLessEqual(max(u+v for u, v in bins), (n+k-1)//k)
                    if k == 2:
                        expected = (s if r % 2 else r)//2 if n % 2 else n*(r % 2)//2
                        self.assertEqual(a, expected)


if __name__ == "__main__":
    unittest.main()
