"""Regression tests for the allocation, certificates, and continuous bounds."""

from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from itertools import product
from math import gcd
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

import packet_batch
from countcuts_check import Reader
from packet_batch import instance
from packet_check import verify as tree
from packet_examples import distinct
from packet_peaks import localize
from packet_planes import proposed, triple, valley, walk
from packet_planes_check import verify as check
from packet_prices import continuous, verify
from packet_reference import pell_data, phase_data, tuned
from packet_split import allocate, generate, propose, round_rows
from profiles_check import parse
from solve import save
from verify import read

HERE = Path(__file__).resolve().parents[1] / "packets"


class EndpointAssignments(TestCase):
    def test_fractional_splits(self):
        rng = Random(43)
        for k in (2, 3, 17, 31):
            counts = [rng.randrange(1, 10**18) for _ in range(64)]
            total = sum(counts)
            loads = [(total + j) // k for j in range(k)]
            weights = [
                [1] + [Q(rng.randint(-10, 10), 11) for _ in range(4)] for _ in counts
            ]
            table = round_rows(weights, counts, loads)
            self.assertEqual(list(map(sum, zip(*table, strict=True))), counts)
            for m, row in zip(loads, table, strict=True):
                self.assertEqual(sum(row), m)
                for j in range(1, 5):
                    error = sum(
                        w[j] * (a - Q(m * c, total))
                        for w, a, c in zip(weights, row, counts, strict=True)
                    )
                    self.assertLessEqual(abs(error), 20)

    def test_ranges_and_reflection(self):
        for spec in [
            {"k": 3, "types": [["1/4", "1/7", 4000]]},
            {"k": 2, "types": [[0, 0, 12000], [-1, 0, 1], [1, 0, 7]]},
            {"k": 3, "types": [[0, 0, 5000], [1, 0, 1]]},
            {"k": 2, "types": [[0, 0, 2048], [-1, 0, 2]]},
        ]:
            report = verify(propose(spec), spec, True)
            self.assertGreaterEqual(Q(report["balanced"]["K"][0]), 1)
            self.assertIn(report["recommended"], ("balanced", "opposite", "cyclic"))
        for spec in (
            {"k": 2, "types": [[0, 0, 2047]]},
            {"k": 2, "types": [[0, 0, 4096], ["7/8", 0, 1]]},
            {"k": 2, "types": [[0, 0, 4096], [-1, "1/65536", 1]]},
            {"k": 2, "types": [[0, 0, 4096], [0, 0, 1]]},
        ):
            with self.assertRaises(ValueError):
                allocate(spec)

    def test_input_bindings_and_capacity(self):
        spec = {"k": 2, "types": [[0, 0, 8192], [-1, 0, 3], [1, 0, 1]]}
        for key, val in (
            ("input", True),
            ("balanced", True),
            ("balanced", 10000),
            ("cyclic", 3),
        ):
            d = propose(spec)
            if key == "input":
                d[key] = deepcopy(spec)
                d[key]["types"][2][-1] = val
            else:
                d[key][0][-1] = val
            with self.assertRaises(ValueError):
                verify(d, spec)

    def test_replay_uses_file(self):
        # These JSONs compare equal in Python. A saved boolean is never a count.
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            f = root / "2-4096-3-0-1.json"
            s = f.with_suffix(".types.json")
            spec = instance(2, 4096, 3, 0, 1)
            save(spec, s)
            doc = propose(spec)
            self.assertEqual(doc["balanced"][0][-1], 1)
            doc["balanced"][0][-1] = True
            save(doc, f)
            with self.assertRaisesRegex(ValueError, "assignment changed"):
                packet_batch.main(root)
            save(propose(spec), f)
            other = deepcopy(spec)
            other["types"][0][1] = False
            save(other, s)
            with self.assertRaisesRegex(ValueError, "parameters changed"):
                packet_batch.main(root)

    def test_replay_checks_provenance(self):
        spec = {"k": 2, "types": [[0, 0, 2048], [-1, 0, 2]]}
        with TemporaryDirectory() as tmp:
            f = Path(tmp) / "doc.json"
            a = generate(spec, f)
            self.assertEqual(generate(spec, f), a)
            doc = read(f)
            doc["balanced"] = [[1025, 0], [1023, 2]]
            verify(doc, spec)
            save(doc, f)
            with self.assertRaisesRegex(ValueError, "differs from producer"):
                generate(spec, f)
            self.assertEqual(read(f), doc)

    def test_tuning(self):
        for n, m, l in (pell_data(24), phase_data(8, "0"), phase_data(8, "0.25")):
            s = instance(2, n // 2, m, l, 1)
            tuned(s, 102)
            s["types"][0][0] = 0
            with self.assertRaises(ValueError):
                tuned(s, 102)

    def test_partial_cover(self):
        with TemporaryDirectory() as t, patch("packet_check.CASES", ((2, 1),)):
            p = Path(t)
            name = "tree-2-1.txt"
            (p / "nodes.json").write_bytes((HERE / "nodes.json").read_bytes())
            content = (HERE / name).read_bytes()
            (p / name).write_bytes(content)
            with redirect_stdout(StringIO()):
                self.assertEqual(tree(p)[0][2], 272)
            for bad in (b".\n", b"!.\n", content[:-2] + b"\n", content[:-1] + b".\n"):
                (p / name).write_bytes(bad)
                with self.assertRaises(ValueError):
                    tree(p, False)


class CompactCertificates(TestCase):
    def test_independent_norm_enclosures(self):
        rng = Random(701)
        for p in (28, 66):
            for data in (
                [[-1, 0, 2], [1, 0, 3], [0, 0, 4]],
                [["2/7", 0, 1], ["-1/4", "3/13", 5], [2, "1/2", 4]],
                [["1/3", "1/1000000", 12], ["1/4", 0, 7], ["3/8", 0, 2]],
                [["-7/5", 0, 4], ["7/5", 0, 4]],
                [[0, 1, 3], [0, 0, 2]],
            ):
                types = parse(data)
                quick = localize(types, p)
                reference = Reader(types, p)
                other = continuous(types, p)
                for _ in range(3):
                    row = tuple(rng.randrange(0, c + 1) for x, y, c in types)
                    a, b, _ = quick(row)
                    c, d, _ = other(row)
                    x, y = reference.enclose(row)
                    self.assertLessEqual(max(a, c, x), min(b, d, y))
        with self.assertRaises(ValueError):
            continuous(parse([[0, 0, 5]]), 48, limit=1)((5,))

    def test_plateau_and_jumps(self):
        self.assertEqual(valley(lambda j: 0, -64, 63), -64)
        for power in (12, 64, 256):
            a = 1 << power

            def cost(u, a=a):
                return a**3 * abs(a * u[0] - (a + 1) * u[1]) + abs(u[1])

            u, b, _, j = walk((2 * a + 1, 2 * a, 4 * a + 1), cost)
            self.assertEqual((cost(u), j), (a, 1))
            self.assertEqual(u[0] * b[1] - u[1] * b[0], 2)

    def test_convex_reference(self):
        rng = Random(108)
        for sizes in product(range(8), repeat=3):
            if sum(sizes) % 2 or (sizes[0] % 2 == sizes[1] % 2 == 0):
                continue
            planes = [
                (rng.randrange(-15, 16), rng.randrange(-15, 16), rng.randrange(13))
                for _ in range(4)
            ]

            def price(w, planes=planes, sizes=sizes):
                self.assertTrue(
                    all(
                        abs(x) <= n and (x - n) % 2 == 0
                        for n, x in zip(sizes, triple(w), strict=True)
                    )
                )
                return max(abs(a * w[0] + b * w[1]) + c for a, b, c in planes)

            u, base, _, _ = walk(sizes, price)
            self.assertEqual(gcd(*u), 1)
            self.assertEqual(u[0] * base[1] - u[1] * base[0], 2)
            best = min(
                price((a, b))
                for a in range(-sizes[0], sizes[0] + 1, 2)
                for b in range(-sizes[1], sizes[1] + 1, 2)
                if abs(a + b) <= sizes[2]
            )
            self.assertEqual(price(u), best)

    def test_group_optimum_only(self):
        spec = {"k": 2, "types": [[-1, 0, 2], [1, 0, 1], [0, 0, 1]]}
        g = 1 << 39
        doc = {
            "format": "pqsp-planes-1",
            "input": spec,
            "bits": 24,
            "row": [2, 0, 0],
            "groups": [0, 0, 1],
            "basis": [0, 1],
            "probes": [[g - 1, 1 - g], None, None, None],
        }
        self.assertFalse(check(spec, doc)["exact_choice"])
        with self.assertRaisesRegex(ValueError, "not certified optimal"):
            check(spec, doc, True)
        doc["row"] = [1, 1, 0]
        # The same pair evaluates the sole rival at its two maxima.
        self.assertTrue(check(spec, doc, True)["exact_choice"])

    def test_valid_and_changed_probes(self):
        spec = distinct(64, 3, 2, 2)
        doc = proposed(spec)
        report = check(spec, doc, True)
        self.assertEqual(report["probes"], 4)
        self.assertEqual(report["K"], ["7.1536058979", "7.1536058980"])
        for i in range(4):
            broken = deepcopy(doc)
            broken["probes"][i] = [0, 0]
            with self.assertRaises(ValueError):
                check(spec, broken, True)
        for tag in ("basis", "groups", "row"):
            broken = deepcopy(doc)
            broken[tag][0] = True
            with self.assertRaises(ValueError):
                check(spec, broken, True)
