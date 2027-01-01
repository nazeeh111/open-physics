"""Run the public entry points, independent player and exact negative controls."""
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import subprocess
import sys
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
cli = run_path(str(HERE/"__main__.py"))
gates = cli["core"]
paired = cli["paired"]
read = gates["read_normal"]


def command(*args, stdin=None, ok=True):
    result = subprocess.run([sys.executable, "-IB", str(HERE), *args],
                            input=stdin, capture_output=True, text=True)
    if ok:
        if result.returncode or result.stderr:
            raise AssertionError(result.stderr or "command failed")
    elif result.returncode == 0 or "Traceback" in result.stderr or "error:" not in result.stderr:
        raise AssertionError((result.returncode, result.stdout, result.stderr))
    return result.stdout


def verify_pair(data):
    with redirect_stdout(StringIO()):
        cli["paired_report"](data)


class Reflections(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixed = json.loads(command("solve", "4", "-6", "-1", "--weights",
                                       "3", "9", "7", "5", "--json"))
        cls.gain = json.loads(command("paired", "1/6", "--digits", "11", "--state", "--json"))

    def test_four_different_weights(self):
        self.assertEqual(self.fixed["interval"], [61448303184707, 61448303184708])
        reply = command("verify", "-", stdin=json.dumps(self.fixed))
        self.assertIn("0.61448303184707", reply)

    def test_weighted_witness(self):
        self.assertEqual(self.gain["interval"], [609142489516, 609142489521])
        p = self.gain
        val = gates["score"](read(p["normal"]), p["state"][0], [1, 2, 2, 1])
        self.assertGreater(val, Q(p["interval"][0], 10**12))
        self.assertLessEqual(val, Q(p["interval"][1], 10**12))
        self.assertIn("supplied state", command("verify", "-", stdin=json.dumps(p)))
        check = deepcopy(p)
        del check["state"]
        verify_pair(check)

    def test_forward_channels_independently(self):
        directory = HERE.parent / "strategy"
        self.assertTrue((directory/"forward.py").is_file(), "the companion player is required")
        with patch.object(sys, "path", [str(directory)]+sys.path):
            from exact import parse
            from forward import score
            extra = [[0, 1, 1, 2, -1], [1, 5, 1, 1, 3], [2, 1, 7, 2, 1],
                     [3, 6, 4, -1, 1], [3, 4, 7, 3, 4], [0, 3, 3, -2, 2]]
            for n, state in [(self.fixed["normal"], self.fixed["state"][0]),
                             (self.gain["normal"], self.gain["state"][0]),
                             (["2", "1,-1", "-2,1", "3"], extra)]:
                channel = json.loads(command("channels", "--", *map(str, n)))
                game = parse(channel)
                self.assertEqual(tuple(game[:2]), (8, 8))
                probability = score(game, [state], "0", 15)
                self.assertEqual(probability["numerator"][1:], [0, 0])
                self.assertEqual(probability["denominator"][1:], [0, 0])
                value = Q(probability["numerator"][0], probability["denominator"][0])
                self.assertEqual(value, gates["score"](read(n), state, [1]*4))

    def test_complex_nonzero_fourth_slot(self):
        result = json.loads(command("solve", "--weights", "7", "1", "4", "5",
                                    "--digits", "8", "--json", "--", "2", "1,-1", "-2,1", "3"))
        self.assertEqual(result["interval"], [57110229, 57110230])
        cli["verify"](result)
        n = read(result["normal"])
        rotate = read(["0,2", "1,1", "-1,-2", "0,3"])
        self.assertEqual(gates["reflected"](n), gates["reflected"](rotate))

    def test_complex_spanning_vectors(self):
        a = [1, "0,1", 1, 0]
        b = [0, 1, 1, 1]
        normals = json.dumps([a, b])
        data = json.loads(command("solve", "--span", normals, "--weights",
                                  "7", "1", "4", "5", "--digits", "9", "--json"))
        self.assertEqual(data["format"], "subspace-1")
        self.assertIn("dimension 2", command("verify", "-", stdin=json.dumps(data)))
        # An invertible nonunimodular change of complex spanning vectors.
        second = [[1, "1,1", 2, 1], ["0,1", 1, "2,1", 2]]
        data["basis"] = second
        cli["verify"](data)
        channels = command("channels", "--span", normals)
        self.assertEqual(channels, command("channels", "--span", json.dumps(second)))
        directory = HERE.parent / "strategy"
        with patch.object(sys, "path", [str(directory)]+sys.path):
            from exact import parse
            from forward import score
            raw = score(parse(json.loads(channels)), data["state"], "0", 12)
            self.assertEqual(raw["numerator"][1:], [0, 0])
            self.assertEqual(raw["denominator"][1:], [0, 0])
            val = Q(raw["numerator"][0], raw["denominator"][0])
            self.assertEqual(val, gates["score"](gates["Subspace"](second),
                                                  data["state"][0], [1]*4))
        data["basis"] = [a, a]
        with self.assertRaises(ValueError):
            cli["verify"](data)
        data["basis"] = [b]
        with self.assertRaises(ValueError):
            cli["verify"](data)

    def test_multiplicities_and_cycle_ties(self):
        std = [[int(i == j) for j in range(4)] for i in range(4)]
        for d in range(5):
            U, N = gates["reflected"](gates["Subspace"](std[:d]))
            self.assertEqual(N, 1)
            self.assertEqual(U, [[((1-2*(i < d))*int(i == j), 0) for j in range(4)]
                                 for i in range(4)])
        for b2, b3 in product((0, 1), repeat=2):
            rows = [[1, -1, 0]]+[std[i] for i, b in ((2, b2), (3, b3)) if b]
            info = command("solve", "--span", json.dumps(rows), "--digits", "14", "--json")
            self.assertEqual(json.loads(info)["interval"], [57481515620563, 57481515620564])
        for bad in ["[0,1,1]", "{}", "[[]]", "[[true,2,3]]", "[[1,2,3],[2,4,6]]",
                    "[[1,2,0],[1,0,2],[2,2,2]]", json.dumps(std+std[:1])]:
            command("channels", "--span", bad, ok=False)
        command("solve", "--span", "[]", "1", "2", "3", ok=False)

    def test_uniform_bounds(self):
        for n, low in [(["1", "-1", "0"], 57481515620563),
                       (["1", "-1", "-1"], 57019410160110)]:
            p = json.loads(command("solve", *n, "--json"))
            self.assertEqual(p["interval"], [low, low+1])
        out = json.loads(command("paired", "0.25", "--digits", "16", "--json"))
        self.assertEqual(out["normal"], [1, -1, 0])
        self.assertTrue(out["interval"][0] < Q(5748151562056304678, 100) < out["interval"][1])

    def test_unused_questions_and_exact_contact(self):
        for k in range(4):
            w = [int(i == k) for i in range(4)]
            lo, hi, state = gates["solve"](read([1, 2, -3, 7]), w, 7)
            self.assertEqual((lo, hi), (9999999, 10000000))
            self.assertTrue(gates["bound_from_blocks"](read([1, 2, -3, 7]), w, hi, 10**7))
            self.assertGreater(gates["score"](read([1, 2, -3, 7]), state, w), Q(lo, hi))

    def test_exact_fallback(self):
        n = read([1, -1, 0])
        target = gates["solve"].__globals__
        with patch.dict(target, {"propose": lambda *args: None}):
            lo, hi, state = gates["solve"](n, [1]*4, 7)
            self.assertEqual((lo, hi), (5748151, 5748152))
            self.assertGreater(gates["score"](n, state, [1]*4), Q(lo, 10**7))

    def test_zero_pivots(self):
        negative = gates["negative"]
        self.assertFalse(negative([[0, 0], [0, -7]], 1, 0, 1))
        mat = [[0, 3], [5, -11]]
        self.assertTrue(negative(mat, 1, 0, 1))
        x, y = negative(mat, 1, 0, 1, True)
        self.assertLess(-10*x*y+11*y*y, 0)
        self.assertFalse(gates["bound_from_blocks"](read([1, -1, 0]), [1]*4, 9, 16))

    def test_rounding_before_and_after_elimination(self):
        for k, t in [(24, 82), (27, 92)]:
            p = Q(24, 25*2**t)
            result = paired["certificate"](p, k)
            self.assertEqual(result["normal"], [1, -1, 0])
            self.assertGreater(paired["verify"](result), 0)
        q = Q(10**38-1, 2*10**38)
        self.assertGreater(paired["verify"](paired["certificate"](q, 32)), 0)

    def test_large_exact_normal(self):
        out = paired["certificate"](Q(1, 6), 32)
        self.assertGreater(paired["verify"](out), 0)
        self.assertGreater(max(map(abs, out["normal"])).bit_length(), 64)
        self.assertEqual(len(read(out["normal"])), 4)

    def test_compactification(self):
        for y, f in [(Q(6, 5), Q(3, 2)), (Q(5), Q(31, 18))]:
            for r, z in product((Q(0), Q(2, 7), Q(1)), repeat=2):
                n = paired["normal"](r, z)
                self.assertTrue(any(n))
                a, d = paired["criterion"](y, f, r, z)
                if z == 1:
                    self.assertEqual(n, (0, -1, 1))
                if r in [0, 1] and z in [0, 1]:
                    x, w = paired["bernstein"](y, f)
                    for s, g in ((a, x), (d, w)):
                        v = g[-int(r)][-int(z)]
                        self.assertEqual((v > 0, v < 0), (s > 0, s < 0))

    def test_reject_false_scores_and_witnesses(self):
        wrong = [[[0, 0, 0, 1, 0]]]
        for key, bad in [("state", wrong), ("state", []), ("digits", True),
                         ("interval", [61448303184700, 61448303184701]),
                         ("interval", [61448303184709, 61448303184710])]:
            with self.subTest(field=key), self.assertRaises((ValueError, ArithmeticError)):
                cli["verify"]({**self.fixed, key: bad})
        for key, bad in [("state", wrong), ("normal", [1, -1, 0]), ("digits", False),
                         ("interval", [609000000000, 609000000004]),
                         ("interval", [610000000000, 610000000001]),
                         ("endpoint", "-1/3"), ("unexpected", None)]:
            with self.subTest(field=key), self.assertRaises((ValueError, ArithmeticError)):
                verify_pair({**self.gain, key: bad})

    def test_reject_bad_input(self):
        for args in [("paired", "1/2"), ("paired", "0"), ("paired", "1/3", "--digits", "33"),
                     ("solve", "0", "0", "0"), ("channels", "2", "0,0,1", "3"),
                     ("solve", "1", "0", "0", "--weights", "0", "0", "0", "0"),
                     ("solve", "1", "0", "0", "--weights", "1", "0", "1", "-3")]:
            command(*args, ok=False)
        for value in [1.5, True, None]:
            with self.assertRaises(ValueError):
                read([1, -1, value])
        for malicious in ['{"field":0,"field":1}', '[]', '{"format":"paired-1"}', '0', '{']:
            command("verify", "-", stdin=malicious, ok=False)


if __name__ == "__main__":
    unittest.main(verbosity=2)
