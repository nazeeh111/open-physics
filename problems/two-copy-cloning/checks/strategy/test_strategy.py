"""Regressions, unfamiliar channels, independent trace checks and negative controls."""

import json
import random
import unittest
from copy import deepcopy
from itertools import product
from pathlib import Path

from exact import parse, read, sign, threshold, unique
from forward import gram, score
from optimize import effect, largest, polynomial, solve
from replay import shift, verify, verify_factors

HERE = Path(__file__).resolve().parent


def wire(dim):
    return {"route": list(range(dim))}


def repeated(gate):
    return {
        who: {q: deepcopy(gate) for q in ("00", "01", "10", "11")} for who in ("alice", "bob")
    }


def phase(t):
    return [1, [0, 1], -1, [0, -1]][t % 4]


def fourier():
    # Same channels as ../channels.py, whose independent density-matrix
    # calculation gives 269/4608 for the two vectors below.
    def dense(g, x, n, m):
        return {
            "scale": 4 * m,
            "kraus": [
                [[phase(g(x, a, k, i)) for i in range(n)] for a in range(4)] for k in range(m)
            ],
        }

    def alice(x, a, k, i):
        return a * (a + 1) + k * (a + 2) + x * (a * a + 2 * a + 3 * k + k * a) + i * (a + k)

    def bob(x, b, l, i):
        return 2 * b + l * l * (b + 1) + x * (b + 2 * l + l * b) + i * (b + 2 * l)

    return {
        "alice": {f"{x:02b}": dense(alice, x, 3, 2) for x in range(4)},
        "bob": {f"{x:02b}": dense(bob, x, 2, 3) for x in range(4)},
    }


def random_game(rng, a, b):
    # Independent complex reflections on outputs and environments,
    # restricted to a random subset of their input columns.
    def gate(n):
        m = rng.choice([4, 8])
        src = rng.sample(range(m), n)
        v = [complex(rng.randrange(-2, 3), rng.randrange(-2, 3)) for _ in range(m)]
        d = sum(int((t * t.conjugate()).real) for t in v) or 1

        def cell(i, j):
            z = d * (i == j) - 2 * v[i] * v[j].conjugate()
            return [int(z.real), int(z.imag)]

        return {
            "scale": d * d,
            "kraus": [
                [[cell(4 * k + i, j) for j in src] for i in range(4)] for k in range(m // 4)
            ],
        }

    return {
        who: {q: gate(n) for q in ("00", "01", "10", "11")}
        for who, n in (("alice", a), ("bob", b))
    }


class Test(unittest.TestCase):
    def roundtrip(self, obj, target="cubic", digits=10):
        game = parse(obj)
        self.assertEqual(effect(game), gram(game))
        report = solve(game, target, digits)
        self.assertEqual(report, json.loads(json.dumps(report)))
        verify(game, report)
        s = score(game, report["state"], target, digits)
        self.assertEqual(report["relation"], s["relation"])
        self.assertEqual(report["interval"], s["interval"])
        self.assertEqual(s, json.loads(json.dumps(s)))
        return report

    def test_phase_witness(self):
        # Independently supplied two-coordinate block. The optimum is (3+sqrt(5))/32.
        z = repeated(wire(1))
        z["alice"]["00"] = {"scale": 2, "kraus": [[[1], [0], [0], [[0, 1]]]]}
        z["alice"]["10"] = {"route": [1]}
        z["bob"]["01"] = {"route": [2]}
        z["bob"]["10"] = {"route": [1]}
        game = parse(z)
        for end, relation in [("8", "above"), ("9", "below")]:
            p = self.roundtrip(z, "0.16362712429686842" + end, 3)
            self.assertEqual(p["relation"], relation)
            self.assertCountEqual(p["factors"], [[1, -6, 4], [1, -2], [1, 0]])
            for row in p["state"][0]:
                row[4] *= -1
            with self.assertRaises(ValueError):
                verify(game, p)

    def test_cubic(self):
        z = read(HERE / "cubic.json")
        p = self.roundtrip(z, digits=22)
        self.assertEqual(p["relation"], "equal")
        self.assertEqual(p["interval"], [5748151562056304678896, 5748151562056304678897])
        # Strict improvement even when the displayed digits do not settle the test.
        s = solve(parse(z), "0.5748151562056304678896", 5)
        self.assertEqual(s["relation"], "above")
        self.assertEqual(score(parse(z), s["state"], s["threshold"], 5)["relation"], "above")
        t = solve(parse(z), "0.5748151562056304678897", 5)
        self.assertEqual(t["relation"], "below")

    def test_degenerate(self):
        for d, value in [(4, "9/16"), (1, "1/4")]:
            z = repeated(wire(d))
            self.assertEqual(self.roundtrip(z, value)["relation"], "equal")
            self.assertEqual(self.roundtrip(z, "0", 1)["relation"], "above")
            self.assertEqual(self.roundtrip(z, "1", 1)["relation"], "below")
        z = repeated({"route": [0, 4, 8]})
        self.assertEqual(self.roundtrip(z, "0.25")["relation"], "equal")

    def test_different_domains(self):
        z = read(HERE / "mixed.json")
        self.assertEqual(self.roundtrip(z, "1/4")["interval"], [2935020275, 2935020276])
        self.assertEqual(
            score(parse(z), read(HERE / "state.json"), "4/45", 12)["relation"], "equal"
        )
        v = [
            [
                [0, 0, 0, 1, 0],
                [1, 1, 1, 0, 2],
                [2, 2, 1, 1, 1],
                [3, 1, 0, 0, -1],
                [3, 0, 0, 2, 0],
            ],
            [[0, 1, 1, 1, -2], [1, 0, 1, 1, 0], [1, 2, 0, 2, 0], [3, 2, 1, 1, 1]],
        ]
        z = fourier()
        self.assertEqual(score(parse(z), v, "269/4608", 20)["relation"], "equal")
        self.roundtrip(z)
        bare = deepcopy(z)
        del bare["alice"]["11"], bare["bob"]["00"]
        self.assertEqual(parse(z), parse(bare))

    def test_channels(self):
        rng = random.Random(9127)
        for j, (a, b) in enumerate(
            [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1), (1, 4), (3, 2)]
        ):
            with self.subTest(dims=(a, b)):
                self.roundtrip(random_game(rng, a, b), ["1/9", "cubic", "0.0625"][j % 3], 7 + j)

    def test_polynomial(self):
        # Unrelated Hermitian matrices stress bordering with degeneracies and negative roots.
        rng = random.Random(1407)
        for n in range(1, 13):
            for rep in range(6):
                w = [{} for _ in range(n)]
                for i in range(n):
                    for j in range(i + 1):
                        if rng.randrange(6) > rep:
                            continue
                        a, b = rng.randrange(-4, 5), rng.randrange(-4, 5) if i != j else 0
                        if (a, b) != (0, 0):
                            w[i][j], w[j][i] = (a, b), (a, -b)
                factors = [polynomial(w, list(range(n)))]
                verify_factors(w, factors)
                for p, q in product(factors, ["0", "3/8", "cubic"]):
                    cut = threshold(q, 1)
                    self.assertEqual(largest(p, cut), shift(p, cut))

    def test_threshold(self):
        for s in ("1e-4", "1/0", "-1", "1.01", "a", "NaN", "1/2/3", 0.25, False):
            with self.assertRaises(ValueError):
                threshold(s, 1)
        self.assertEqual(sign((0, 0, 0)), 0)
        self.assertEqual(sign((-5748151562056304678896 * 16, 10**22, 0)), 1)
        self.assertEqual(sign((-5748151562056304678897 * 16, 10**22, 0)), -1)
        with self.assertRaises(ValueError):
            json.loads('{"00":1,"00":2}', object_pairs_hook=unique)

    def test_reject_bad_channels(self):
        for channel in [
            wire(2),
            {"route": [0, 0, 1]},
            {"route": [1, 2, False]},
            {"route": [1, 2, 3], "scale": 1},
            {"scale": 1, "kraus": []},
            {"scale": 1, "kraus": [[[1], [0], [0]]]},
            {"route": [1, 2, -3]},
        ]:
            z = read(HERE / "mixed.json")
            z["alice"]["00"] = channel
            with self.assertRaises(ValueError):
                parse(z)
        for change in ("denominator", "phase", "discarded", "missing", "unknown"):
            z = read(HERE / "mixed.json")
            if change == "denominator":
                z["bob"]["10"]["scale"] += 1
            if change == "phase":
                z["alice"]["01"]["kraus"][0][3][0] = [0, -1]
            if change == "discarded":
                z["bob"]["00"] = wire(3)
            if change == "missing":
                del z["bob"]["11"]
            if change == "unknown":
                z["bob"]["101"] = wire(2)
            with self.assertRaises(ValueError):
                parse(z)

    def test_tamper(self):
        game = parse(read(HERE / "mixed.json"))
        proof = json.loads(json.dumps(solve(game, "1/4", 12)))
        for k, v in [
            ("scale", 1),
            ("dimensions", [2, 3]),
            ("relation", "below"),
            ("threshold", "1"),
            ("digits", 0),
            ("interval", [0, 1]),
            ("state", [[[0, 0, 0, 1, 0]]]),
            ("factors", [[1, 0]]),
            ("extra", True),
        ]:
            with self.assertRaises(ValueError, msg=k):
                verify(game, proof | {k: v})
        proof["factors"][0][-1] += 1
        with self.assertRaisesRegex(ValueError, "characteristic polynomial"):
            verify(game, proof)
        for v in [
            [],
            [[]],
            [[[0, 0, 0, 0, 0]]],
            [[[0, 0, 0, 1, 0]] * 2],
            [[[4, 0, 0, 1, 0]]],
            [[[0, 0, 0, 1.0, 0]]],
            [[[0, 0, -1, 1, 0]]],
            [[[0, 0, 0, [1, 0], 0]]],
        ]:
            with self.assertRaises(ValueError):
                score(game, v, "1", 10)


if __name__ == "__main__":
    unittest.main(verbosity=2)
