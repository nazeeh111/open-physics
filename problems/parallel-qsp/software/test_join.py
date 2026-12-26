"""The producer uses alternating halves. The checker uses contiguous halves."""
import copy
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from algebra import mul, power
from join import start, search, load_job
from join_check import replay, verify
from reserve_batch import instance
from verify import read
from solve import save


def fixture(layer1, layer2, intervals, bins, gap=10, accuracy=8, bits=128):
    B = 1 << bits
    layers = [layer1] + ([layer2] if layer2 else [])
    poly = [1]
    roots = {"bits":bits,"layers":[]}
    for f,d in layers:
        roots["layers"].append(dict(coef=f, power=d, centers=[[-B*f[0]//f[1], 0]]))
        poly = mul(poly, power(f,d))
    job = dict(k=2,gap=gap,accuracy=accuracy,order=list(range(len(poly)//2)),
               best={"bins":bins, "norms":intervals[:2]}, whole=intervals[-1], baselines={},
               actions=[],cuts=[],nodes=0)
    core = dict(format="pqsp-1",polynomial=list(map(str,poly)),job=job,roots=roots)
    return dict(format="pqsp-join-1",core=core,points=[[-B,B]],relax=True),poly


def loose():
    B=1 << 128
    return fixture(([1,2],4),([-1,2048],2),[
        [2473901162495,2479940960256,B],
        [2471485833215,2471485833217,B],
        [5560843124735,5560843124737,B]],[[0],[1,2]])


def common():
    B=1 << 128
    S=1 << 36
    return fixture(([1,2],4),None,[
        [9*S//4-1,(9*S//4)*2053//2048,B],
        [9*S//4-1,(9*S//4)*2053//2048,B],
        [81*S//16-1,81*S//16+1,B]],[[0],[1]])


def huge():
    S=1 << 15028
    B=1 << 15200
    return fixture(([2,1],2),([3,1],2),[
        [9*S-1,9*S+1,B],[16*S-1,16*S+1,B],[144*S-1,144*S+1,B]],[[0],[1]],gap=24,accuracy=15000,bits=15200)


class PrecisionBoundary(unittest.TestCase):
    def test_loose_survivors(self):
        doc, poly = loose()
        out = verify(doc, poly, complete=True)
        self.assertEqual((out["strict_survivors"],out["relaxed_survivors"]), (3,2))
        self.assertFalse(out["winner_proved"])
        self.assertEqual(out["optimal_squared"][0], 1)
        self.assertGreaterEqual(out["optimal_squared"][1], 1)

    def test_externally_proved_maximum(self):
        doc, poly = common()
        result = verify(doc, poly, complete=True, winner=True)
        self.assertEqual(result["optimal_squared"], (1,1))
        self.assertEqual(result["status"], "universal")

    def test_cli_large_exact_rational(self):
        doc, poly = huge()
        with TemporaryDirectory() as d:
            path = Path(d)/"cert"
            inp = Path(d)/"input"
            save(doc,path)
            save(poly,inp)
            argv = [sys.executable, "-BO", str(Path(__file__).with_name("join_check.py")),
                    str(path), "--input", str(inp), "--complete", "--winner"]
            result = subprocess.run(argv, text=True, capture_output=True, check=True)
            lo, hi = result.stdout.splitlines()[-1].split()[1:]
            def parse(v):
                a,_,b = v.partition("/")
                return Q(int(a,0), int(b or "1",0))
            self.assertEqual((parse(lo),parse(hi)),verify(read(path),poly)["optimal_squared"])
            self.assertGreater(parse(hi).denominator.bit_length(), 15000)


class GlobalCuts(unittest.TestCase):
    def test_exact_mask_replay(self):
        rng = Random(572)
        # Synthetic scores deliberately include zeros and exact threshold ties.
        for n in range(2, 12):
            z = [(i, 1) for i in range(n)]
            incumbent = [list(range(n//2)), list(range(n//2, n))]
            for runs in range(6):
                pairs = [([rng.randrange(1+(j % 5)+1) for _ in range(n)],
                          [rng.randrange(1+(j % 4)+1) for _ in range(n)]) for j in range(runs)]
                t = rng.randrange(1, 1 << n)
                a = [s for s in combinations(range(n), n//2) if n % 2 or 0 in s]
                self.assertEqual(len(a), comb(n, n//2)//(1 if n % 2 else 2))
                kept = [s for s in a if all(prod((x[i] if i in s else y[i])
                        for i in range(n))*3 < t for x, y in pairs)]
                exact, ct, _ = replay(z, pairs, t, 3, incumbent, False)
                self.assertEqual(ct, len(kept))
                self.assertEqual(exact, all(list(s) == incumbent[0] for s in kept))

    def test_against_exhaustive(self):
        # Asymmetric, singular and repeated lists, including odd cardinalities.
        for points in ((1, 1), (-5, -4, 2), (0, 0, 1, 2, 3), (-6, -5, -1, 1, 2, 5),
                       (0, -2, 1, 1, -2, 3, 4), (-4, -4, 1, 4, 4, 1, -3, -1)):
            q = [Q(1)]
            for t in points:
                q = mul(q, [-Q(t, 5), 1])
            p = power(q, 2)
            n = len(points)
            job, data = start(p, sample=12)
            with TemporaryDirectory() as d:
                got = search(job, data, Path(d)/"cert")
            low = min(prod(data.norm(g).lo for g in (s,tuple(i for i in range(n) if i not in s)))
                      for s in combinations(range(n), n//2))
            top = prod(v[1] for v in job["core"]["job"]["best"]["norms"])
            self.assertLessEqual(top*(1 << 24), low*((1 << 24)+1))
            self.assertNotEqual(got["status"], "partial")

    def test_resume_and_reject(self):
        poly, _ = instance(("cos", 16, 2, 4))
        with TemporaryDirectory() as d:
            p = Path(d)/"cert"
            doc, data = start(poly, sample=1024)
            r = search(doc, data, p, 3)
            self.assertEqual(r["status"], "partial")
            self.assertEqual(r["cuts"], 3)
            with self.assertRaises(ValueError):
                verify(read(p), poly, complete=True)
            doc, data = load_job(p, poly)
            r = search(doc, data, p)
            self.assertTrue(r["winner_proved"])
            self.assertEqual(r["partitions"], 6435)
            self.assertLessEqual(r["cuts"], 18)
            self.assertLess(r["optimal_squared"][1], Q("1.3592"))
            for change in (
                    lambda j: j.update(points=[[0, 0]]),
                    lambda j: j["points"][0].__setitem__(1, 1 << 512),
                    lambda j: j["points"][0].__setitem__(1, True),
                    lambda j: j["core"]["job"].update(k=3),
                    lambda j: j["core"]["job"]["best"]["norms"][0].__setitem__(1, 1),
                    lambda j: j["core"]["job"].update(actions=[-1], nodes=1),
                    lambda j: j["core"]["polynomial"].__setitem__(0, "3/2")):
                changed = copy.deepcopy(doc)
                change(changed)
                with self.assertRaises(ValueError):
                    verify(changed, poly, complete=True, winner=True)

    def test_near_optimum_requires_a_distinct_flag(self):
        p = [Q(1)]
        for r in [-5, -3, 5]:
            p = mul(p, [-Q(r, 5), 1])
        poly = power(p, 2)
        with TemporaryDirectory() as d:
            path = Path(d)/"tie"
            job, data = start(poly, sample=12, accuracy=32)
            got = search(job, data, path)
            self.assertFalse(got["winner_proved"])
            self.assertTrue(job["relax"])
            self.assertEqual(got["status"], "joined")
            with self.assertRaises(ValueError):
                verify(read(path), poly, winner=True)


if __name__ == "__main__":
    unittest.main()
