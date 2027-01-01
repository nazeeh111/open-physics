"""Independent checks for the decoder values and state response bounds."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path
import copy
import json
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
w = run_path(str(HERE/"weights.py"))
st = run_path(str(HERE/"responses.py"))
bits = range(2)


def reuse_columns(d):
    """Normalized columns have all nonzero amplitudes 1/d^2."""
    bits=(0,1)
    basis=range(d)
    def word(side,i,r,k):
        return (r,k,k) if side==i else (k,r,k)
    columns={}
    for i in bits:
        columns[("L",i)]={(r,s,(r,s,k),word(1,i,k,t))
                            for r,s,k,t in product(basis,repeat=4)}
        columns[("R",i)]={(r,s,word(0,i,k,t),(r,s,k))
                            for r,s,k,t in product(basis,repeat=4)}
    for i,a,b in product(bits,repeat=3):
        columns[("M",i,a,b)]={(r,s,word(0,a,s if i else r,k),
                                     word(1,b,r if i else s,t))
                                for r,s,k,t in product(basis,repeat=4)}
    return {"".join(map(str, v)) if v[0] != "M" else
            "XY"[v[1]]+str(v[2])+str(v[3]): c for v, c in columns.items()}


def decode(r, s, a, b, q):
    """Act with the forward permutations and compare the returned bits."""
    g, k = a
    h, l = b
    if q in (0, 3):
        i, j, other, first, second = (g, k, b, r, s) if not q else (h, l, a, s, r)
        if i ^ (j >> 1) == first and i ^ (j & 1) == second:
            return i ^ (j >> 1) ^ (j & 1), other
        return None
    if (g, h) != ((r, s) if q == 1 else (s, r)):
        return None

    def residual(bit, slot):
        if slot == 3:
            return 3
        if q == 2:
            slot = (1, 2, 0)[slot]
        return (1, 0, 2)[slot] if bit else slot
    return residual(g, k), residual(h, l)


def cycle_scores(data):
    results = []
    for q in range(4):
        residual = defaultdict(Q)
        for cell, value in data.items():
            tag = decode(*cell, q)
            if tag is not None:
                residual[tag] += value
        results.append(sum(x*x for x in residual.values()) /
                       (4*sum(x*x for x in data.values())))
    return results


class TestValues(unittest.TestCase):
    def test_physical_reuse(self):
        for d in (2, 3, 5):
            labels, g = w["gram"]("reuse", d)
            c = reuse_columns(d)
            for i, (_, u) in enumerate(labels):
                for j, (_, v) in enumerate(labels):
                    self.assertEqual(Q(len(c[u] & c[v]), d**4), g[i][j])

    def test_reuse_closure(self):
        # Contract an endpoint exactly on every physical column. For a mixed
        # projector applied to L or R, test the logical player first. This
        # already lands in the claimed mixed accepted vector.
        for d in (2, 3, 4):
            c = reuse_columns(d)
            for side in bits:
                for name, words in c.items():
                    projected = defaultdict(int)
                    for r, s, a, b in words:
                        p = b if side else a
                        if (r, s) != p[:2]:
                            continue
                        for i, j in product(range(d), repeat=2):
                            z = (i, j, p[2])
                            projected[i, j, a if side else z, z if side else b] += 1
                    target = "LR"[side]
                    if name[0] in "LR":
                        mult = d*d if name[0] == target else 1
                        key = target+name[1]
                    else:
                        i = "XY".index(name[0])
                        mult = d if int(name[1+side]) == i else 1
                        key = target+name[2-side]
                    self.assertEqual(dict(projected), dict.fromkeys(c[key], mult))

                for j, i in product(bits, repeat=2):
                    projected = defaultdict(int)
                    name = "LR"[side]+str(j)
                    for r, s, a, b in c[name]:
                        p = b if not side else a
                        digit = j ^ (1-side)
                        wire = i ^ (1-side)
                        if p[digit] != (r, s)[wire]:
                            continue
                        for k in range(d):
                            v, z = [r, s], list(p)
                            v[wire] = z[digit] = k
                            projected[v[0], v[1], tuple(z) if side else a, b if side else tuple(z)] += 1
                    key = "XY"[i]+(str(i)+str(j) if not side else str(j)+str(i))
                    self.assertEqual(dict(projected), dict.fromkeys(c[key], 1))

    def test_six_qubit_gain(self):
        # Test all four contractions on the integer witness for t=2/3.
        a = [[5, 0, 0, 0], [0, 4, 3, 0], [0, -3, 4, 0], [0, 0, 0, 5]]
        b = [a[i] for i in (0, 2, 1, 3)]
        v = defaultdict(int)
        insertions = defaultdict(dict)
        for r, s, i, j, k in product(bits, bits, range(4), range(4), range(4)):
            ref = 2*r+s
            row = (ref, i, j)
            for m, x in enumerate([int(ref == i and j == k), int(ref == j and i == k),
                                   a[i][2*r+k//2]*b[j][2*s+k%2],
                                   b[i][2*s+k//2]*a[j][2*r+k%2]]):
                insertions[m, k][row] = x
                if k == 0:
                    v[row] += (15 if m < 2 else 2)*x
        mass = sum(x*x for x in v.values())
        self.assertEqual(mass, 42658)
        cost = Q(0)
        for (m, k), col in insertions.items():
            num = sum(x*v[row] for row, x in col.items())
            self.assertEqual(num, (255 if m < 2 else 8752) if k == 0 else 0)
            cost += Q(7 if m < 2 else 17, 48)*Q(num, 2 if m < 2 else 50)**2
        self.assertEqual(cost/mass-Q(119, 192), Q(9299, 79983750))

    def test_physical_cycle(self):
        labels, g = w["gram"]("cycle", 2)
        for seed in range(1, 12):
            x = [(17*(seed+i)**3 % 29) - 12 for i in range(6)]
            data = st["build_state"]({label: val for (_, label), val in zip(labels, x)})
            self.assertEqual(cycle_scores(data), w["question_scores"]("cycle", 2, g, labels, x))

    def test_intervals(self):
        jobs = [
            ([1, 1, 1, 1], 57481515620563, 57019410160110),
            ([1, 3, 3, 3], 60562621181251, 60645147022898),
            ([3, 9, 7, 5], 61237995739811, 61438605499052),
            ([1, 2, 2, 1], 60685095606583, 60840721950568),
            ([1, 1, 1, 0], 64179684322636, 64656420692863),
        ]
        for p, a, b in jobs:
            data = w["calculate"](p, 2, 14)
            scores = w["verify"](data)
            self.assertEqual([v["lower"] for v in data["results"]], [a, b])
            trial = st["build_state"](data["results"][0]["coefficients"])
            self.assertEqual(scores[0], cycle_scores(trial))

    def test_boundary_and_asymmetry(self):
        for d in (2, 3):
            for subset in product(bits, repeat=4):
                if not any(subset):
                    continue
                p = [x*y for x, y in zip((2, 5, 13, 7), subset)]
                data = w["calculate"](p, d, 6)
                w["verify"](data)
                if d == 2 and 0 in p:
                    a, b = data["results"]
                    self.assertLessEqual(a["lower"], b["lower"])
        for p in ([".02", "7/4", "0", "10"], [1, 19, 7, 0], [9, 0, 5, 7]):
            w["verify"](w["calculate"](p, 14, 12))

    def test_negative_control(self):
        good = w["calculate"]([1]*4, 2, 11)
        for tag in ("labels", "upper", "lower", "wrong state", "inactive", "missing"):
            data = copy.deepcopy(good)
            a, b = data["results"]
            if tag == "labels":
                data["weights"]["wrong"] = data["weights"].pop("10")
            elif tag == "upper":
                a["lower"] -= 1
                a["upper"] -= 1
            elif tag == "lower":
                b["lower"] += 1
                b["upper"] += 1
            elif tag == "wrong state":
                a["coefficients"]["X2"] = -1
            elif tag == "inactive":
                data["weights"]["00"] = "0"
            else:
                a["coefficients"].pop("R")
            with self.assertRaises(ValueError, msg=tag):
                w["verify"](data)

    def test_pivots(self):
        for i, j, k in product(range(-2, 3), repeat=3):
            a = [[Q(i), Q(j)], [Q(j), Q(k)]]
            expected = i >= 0 and k >= 0 and i*k >= j*j
            self.assertEqual(w["negative_direction"](a) is None, expected)
            self.assertEqual(w["psd_by_polynomial"](a), expected)


class TestStates(unittest.TestCase):
    def compare(self, z, optimal=True, digits=10):
        ans = st["assess"](z, digits)
        actual = cycle_scores(z)
        for q, (value, low, high, status) in zip(range(4), ans.values()):
            self.assertEqual(actual[q], value)
            self.assertTrue(value <= low <= high <= 1)
            if optimal:
                self.assertEqual(status, "optimal")
                self.assertEqual(value, high)
        return ans

    def test_paired(self):
        for t in (Q(1, 9), Q(5, 13), Q(39, 100), Q(2, 3), Q(881, 1000)):
            ans = self.compare(st["paired"](t))
            s = 2/t
            e = 1+16/(s-1-t)
            p = (4+s)/(2*(8+e+s))
            q = Q(1, 2)-p
            self.assertEqual(2*p*ans["00"][0]+2*q*ans["01"][0], (4+s)*q/4)

    def test_perturbed(self):
        z = st["paired"](Q(5, 13))
        z = {k: x*(1+Q(13*i-103, 10000)) for i, (k, x) in enumerate(z.items())}
        self.compare(st["read"](st["export"](z), w["number"]))

    def test_beyond_threshold(self):
        for t in (Q(882, 1000), Q(19, 20)):
            ans = self.compare(st["paired"](t), False)
            for q in ("00", "11"):
                v, lo, hi, tag = ans[q]
                self.assertEqual(tag, "improvable")
                self.assertTrue(v < lo and hi-lo < Q(1, 10**8))
            self.assertEqual(ans["01"][3], "optimal")
            self.assertEqual(ans["10"][3], "optimal")

    def test_unbalanced(self):
        z = st["paired"](Q(3, 8))
        z[0, 0, (0, 0), (0, 0)] *= 100
        self.assertEqual(self.compare(z, False)["01"][3], "undecided")

    def test_cli_round_trip(self):
        def run(argv, data="", ok=True):
            p = subprocess.run([sys.executable, "-IB", str(HERE/"__main__.py"), *argv],
                               input=data, text=True, capture_output=True)
            self.assertEqual(p.returncode == 0, ok, p.stderr)
            return p.stdout
        report = run(["weights", "0.2", "3/5", "8", "9", "--json"])
        self.assertIn("passed", run(["verify", "-"], report))
        doc = json.loads(run(["template", "5/13"]))
        self.assertEqual(run(["state", "-"], json.dumps(doc)).count(" optimal"), 4)
        for t in ("0.38483423456789012345678901234567890123456789", "0." + "38"*49):
            data = run(["template", t])
            self.assertEqual(run(["state", "-"], data).count(" optimal"), 4)
        for k in ("-1", "1/0", "1e6", "NaN"):
            run(["weights", "2", k, "3", "1"], ok=False)
        run(["verify", "-"], '{"x":1,"x":2}', ok=False)
        run(["state", "-"], '{"bad":0}', ok=False)
        run(["weights", "0", "0", "0", "0"], ok=False)


if __name__ == "__main__":
    unittest.main(verbosity=2)
