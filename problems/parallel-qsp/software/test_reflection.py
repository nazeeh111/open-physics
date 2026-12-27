"""Regression and small exhaustive checks for the two independent screens."""

import contextlib
import io
import itertools
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from unittest.mock import patch

from cases import transform
from markers_check import check as certify_cover
from reflection_batch import prices
from solve import save
from verify import read

import reflection as make
import reflection_check as audit
from markers import solve as make_cover


class Reflected(unittest.TestCase):
    def test_all_small_windows(self):
        for n in range(1, 8):
            for a in ([1] * n, [i * i % 5 for i in range(n)], [3**i for i in range(n)]):
                data = {
                    d: abs(sum(t * q for t, q in zip(a, d)))
                    for d in itertools.product((-1, 0, 1), repeat=n)
                    if d.count(0) % 2 == 0 and d[::-1] <= (0,) * n
                }
                best, d = make.closest(a)
                self.assertEqual(best, min(data.values()))
                self.assertEqual(best, data[tuple(d)])
                for width in (0, 2, sum(a)):
                    wanted = sorted(t for t, s in data.items() if s <= width)
                    self.assertEqual(
                        wanted,
                        sorted(map(tuple, audit.residue_words(a, width, 100000))),
                    )
                    self.assertEqual(wanted, sorted(map(tuple, make.near(a, width))))
        w = list(audit.residue_words([1] * 4, 0, 100))
        self.assertEqual(len(w), 10)
        self.assertEqual(sum(len(list(audit.completions(d))) for d in w), 12)

    def test_all_small_allocations(self):
        for m in range(1, 7):
            z = [(j + 11, j + 20) for j in range(m)]
            small = list(audit.residue_words([1] * m, m, 10000))
            found = set()
            for d in small:
                self.assertEqual(sorted(make.options(d)), sorted(audit.completions(d)))
                for w in audit.completions(d):
                    f, g = make.bins(z, w)
                    self.assertEqual(sorted(f), sorted(audit.atoms(z, w, 1)))
                    self.assertEqual(sorted(g), sorted(audit.atoms(z, w, -1)))
                    for k in (1, -1):
                        for h in (f, g):
                            found.add(tuple(sorted((k * x, y) for x, y in h)))
            self.assertEqual(len(found), comb(2 * m, m))

    def test_staged_and_cli(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            inp, proof = folder / "in.json", folder / "proof.json"
            p = transform("gauss", 22, 2, 4)
            save(list(map(str, p)), inp)
            candidate = make.run(p, proof, pause=True)
            self.assertEqual(candidate["checked"], 0)
            with self.assertRaises(ValueError):
                audit.check(read(proof), p)
            saved = proof.read_bytes()
            with self.assertRaises(ValueError):
                make.run(transform("gauss", 22, 2, 3), proof, resume=True)
            self.assertEqual(saved, proof.read_bytes())
            r = make.run(p, proof, resume=True)
            lo, hi = r["bounds"]
            self.assertGreater(lo, 1)
            self.assertLess(hi, Q("1.000000000593"))
            self.assertEqual(
                (r["partitions"], r["patterns"], r["checked"]), (352716, 1, 3)
            )
            for mod, ext in ((make, ["--resume"]), (audit, [])):
                for exact in (False, True):
                    args = (
                        ["test", str(inp), str(proof)]
                        + ext
                        + (["--exact"] if exact else [])
                    )
                    with (
                        patch("sys.argv", args),
                        contextlib.redirect_stdout(io.StringIO()) as s,
                    ):
                        mod.main()
                    a, b = map(Q, s.getvalue().split("between ")[-1].split(" and "))
                    self.assertLessEqual(a, lo - 1)
                    self.assertGreaterEqual(b, hi - 1)
                    if exact:
                        self.assertEqual((a, b), (lo - 1, hi - 1))
            cert = read(proof)
            for fault in (
                "width",
                "cut",
                "point",
                "symbol",
                "degree",
                "center",
                "budget",
            ):
                doc = deepcopy(cert)
                if fault == "width":
                    doc["width"] = 0
                if fault == "cut":
                    doc["cuts"].pop()
                if fault == "point":
                    doc["cuts"][0][1:] = [0, 0]
                if fault == "symbol":
                    doc["best"][0] = 0
                if fault == "degree":
                    doc["polynomial"].pop()
                if fault == "center":
                    doc["centers"][0][0] += 24
                if fault == "budget":
                    doc["upper"] = [1 << doc["precision"]] * 2
                with self.subTest(fault=fault), self.assertRaises(ValueError):
                    audit.check(doc, p)

    def test_marker_split(self):
        from solve import create

        with tempfile.TemporaryDirectory() as d:
            p = transform("cos", 16, 2, 4)
            core, _ = create(p, 2, sample=1)
            file = Path(d) / "points.json"
            self.assertEqual(make_cover(core, file, p)["lower"], 3)
            proof = read(file)
            self.assertEqual(certify_cover(core, proof, p, True)["upper"], 3)
            for fault in ("cover", "witness", "shape", "binding"):
                doc = deepcopy(proof)
                if fault == "cover":
                    doc["points"] = [0, 0, 0]
                if fault == "witness":
                    doc["witness"][0][1] = 1
                if fault == "shape":
                    doc["witness"][0] = doc["witness"][1]
                if fault == "binding":
                    doc["polynomial"][0] = 0
                with self.subTest(fault=fault), self.assertRaises(ValueError):
                    certify_cover(core, doc, p, True, max_boxes=2000)

    def test_comparison(self):
        row = prices(transform("gauss", 22, 2, 4))
        self.assertEqual((row["word_runs"], row["half_runs_hi"]), (289740, 289740))
        self.assertEqual((row["mixed_runs_lo"], row["mixed_runs_hi"]), (3393, 3393))


if __name__ == "__main__":
    unittest.main()
