"""Small independent problems, malformed certificates and restart behavior."""

import itertools
import subprocess
import sys
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

import cheb_power as make
import cheb_power_check as reader
from algebra import power
from cases import cheb
from cheb_power_batch import row
from solve import advance, create, save
from verify import check, read


class Powers(unittest.TestCase):
    def test_candidates(self):
        # Disregard both recursions. Start with the full Cartesian product.
        for m, p in ((2, 7), (4, 9), (6, 5), (8, 3)):
            candidates = set()
            for w in itertools.product(range(-p, p + 1, 2), repeat=m):
                if w[0] != 1 or abs(w[-1]) != 1 or sum(w):
                    continue
                if any(abs(u + v) > 2 for u, v in itertools.pairwise(w)):
                    continue
                candidates.add(min(w, tuple(w[-1] * t for t in reversed(w))))
            for generate in make.allowed, reader.all_words:
                got = list(generate(m, p, 500000))
                self.assertCountEqual(candidates, got)

    def test_small_general_solver(self):
        # Expand the target into exact integer coefficients, isolate again
        # and use the general solver with no inverse-Laplacian restriction.
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            for m, p in ((2, 3), (4, 1), (4, 3), (6, 1)):
                poly = power(cheb(m), 2 * p)
                rec, dom = create(poly, 2, bits=112, accuracy=32, sample=40)
                advance(rec, dom, folder / "general.json", None)
                report = check(read(folder / "general.json"), poly, 2, complete=True)
                a, b = report["optimal_squared"]
                lo, hi = make.run([m, p], folder / f"{m}-{p}.json")["bounds"]
                self.assertLessEqual(lo**2, b)
                self.assertLessEqual(a, hi**2)
                self.assertLess(b - a, Q(1, 10000))

    def test_switch_and_units(self):
        with tempfile.TemporaryDirectory() as d:
            for p, amount, trial in (
                (2, "1", 73780),
                (3, "5.828427124746", 85142057),
                (15, "5.828427124746", 85142057),
                (17, "5.747824969511", 80529090),
            ):
                path = Path(d) / f"switch{p}.json"
                r = make.run([4, p], path)
                lo, hi = r["bounds"]
                self.assertLessEqual(Q(amount) - Q(1, 10**12), lo)
                self.assertLessEqual(hi, Q(amount) + Q(1, 10**12))
                self.assertEqual((reader.trials(lo), reader.trials(hi)), (trial, trial))
                self.assertEqual(
                    max(read(path)["best"]), 0 if p == 2 else 3 if p == 17 else 1
                )
                if p == 3:
                    self.assertEqual(r["cuts"], 1)
                    # One factor has zero multiplicity at the positive inner root.
                    w = make.triangle(4)
                    proof = read(path)
                    _, points, _ = make.evaluate(
                        proof["centers"], p, w, proof["bits"], proof["ticks"]
                    )
                    self.assertEqual(list(map(len, points)), [4, 4])

    def test_checkpoint_and_cli(self):
        pair = [4, 15]
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            inp = folder / "input.json"
            proof = folder / "proof.json"
            save(pair, inp)
            self.assertEqual(make.run(pair, proof, pause=True)["stage"], "seed")
            seed = proof.read_bytes()
            with self.assertRaisesRegex(ValueError, "unproved"):
                reader.check(read(proof), pair)
            with self.assertRaisesRegex(ValueError, "limit"):
                make.run(pair, proof, resume=True, limit=1)
            with self.assertRaisesRegex(ValueError, "input mismatch"):
                make.run([4, 17], proof, resume=True)
            self.assertEqual(proof.read_bytes(), seed)
            reports = []
            for mod, extra in ((make, ["--resume"]), (reader, [])):
                r = subprocess.run(
                    [sys.executable, "-BO", mod.__file__, str(inp), str(proof), *extra],
                    text=True,
                    capture_output=True,
                    check=True,
                )
                reports.append(r.stdout)
            self.assertEqual(reports[0], reports[1])
            self.assertIn("85142057 to 85142057", reports[0])
            final = proof.read_bytes()
            self.assertEqual(make.run(pair, proof, resume=True)["stage"], "searched")
            self.assertEqual(final, proof.read_bytes())

    def test_reject_changes(self):
        pair = [4, 3]
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "proof.json"
            make.run(pair, path)
            doc = read(path)
        for change in (
            lambda t: t["peaks"][0].pop(),
            lambda t: t["peaks"][1].__setitem__(1, 0),
            lambda t: t["best"].__setitem__(0, True),
            lambda t: t["best"].__setitem__(1, 1),
            lambda t: t["centers"].reverse(),
            lambda t: t["centers"].__setitem__(0, t["centers"][0] + 10),
            lambda t: t["grid"].__setitem__(2, 2 << t["bits"]),
            lambda t: t["cuts"].clear(),
            lambda t: t["cuts"].extend(t["cuts"][:1]),
            lambda t: t["cuts"][0].__setitem__(2, 2 << t["bits"]),
            lambda t: t["cuts"][0].__setitem__(1, 0),
            lambda t: t.update(stage="triangle"),
        ):
            changed = deepcopy(doc)
            change(changed)
            with self.assertRaises(ValueError):
                reader.check(changed, pair)
        for wrong in ([], [False, 1], [3, 3], [4, 0], [4, 1.5]):
            with self.assertRaises(ValueError):
                reader.check(doc, wrong)

    def test_boundary_and_large_power(self):
        for m, p in ((4, 36 * 4**4 - 1), (4, 36 * 4**4 + 1), (32, 10**60 + 1)):
            doc = make.start([m, p], 80)
            make.finish(doc, 500000)
            expected = "triangle" if p > 36 * m**4 else "searched"
            result = reader.check(doc, [m, p])
            self.assertEqual(result["stage"], expected)
            self.assertEqual(doc["best"], make.triangle(m))
            a, b = result["bounds"]
            self.assertLess(b - a, Q(1, 10**12))
            if m == 32:
                self.assertEqual((reader.trials(a), reader.trials(b)), (38941268,) * 2)

    def test_batch_validates_before_writing(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            for m in (2, 4):
                inp = folder / f"t{m}-1.json"
                dest = folder / f"t{m}-1.proof.json"
                for p in (True, 3):
                    save([m, p], inp)
                    with self.assertRaises(ValueError):
                        row(folder, m, 1, True)
                    self.assertFalse(dest.exists())
                save([m, 1], inp)
                first = row(folder, m, 1, True)
                before = dest.read_bytes()
                for p in (True, 3):
                    save([m, p], inp)
                    for build in (False, True):
                        with self.assertRaises(ValueError):
                            row(folder, m, 1, build)
                        self.assertEqual(before, dest.read_bytes())
                save([m, 1], inp)
                self.assertEqual(first, row(folder, m, 1, False))
                self.assertEqual(first, row(folder, m, 1, True))
