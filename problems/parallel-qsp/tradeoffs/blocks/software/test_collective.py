"""Independent finite checks for collective.py, including negative CLI cases."""

import contextlib
import io
import json
import unittest
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod

import collective as c


def tableau_levels(n):
    """Shape dimensions by growing standard tableaux one box at a time."""
    levels = [{(): 1}]
    for _ in range(n):
        level = Counter()
        for shape, count in levels[-1].items():
            for i, row in enumerate((*shape, 0)):
                if i == 0 or row < shape[i - 1]:
                    child = (*shape[:i], row + 1, *shape[i + 1 :])
                    level[child] += count
        levels.append(level)
    return levels


def cells(shape):
    return {(i, j) for i, row in enumerate(shape) for j in range(row)}


def ribbon_sign(outer, inner):
    """Murnaghan-Nakayama, including disconnected and square exclusions."""
    if not inner < outer:
        return 0
    strip = outer - inner
    for i, j in strip:
        if {(i + 1, j), (i, j + 1), (i + 1, j + 1)} <= strip:
            return 0
    reached = {next(iter(strip))}
    while True:
        neighbors = {
            (i + di, j + dj)
            for i, j in reached
            for di, dj in ((-1, 0), (1, 0), (0, 1), (0, -1))
        }
        new = reached | (neighbors & strip)
        if new == reached:
            break
        reached = new
    return (-1) ** (len({i for i, _ in strip}) - 1) if reached == strip else 0


def rsk(word):
    """Row insertion, bumping the first strictly larger letter."""
    tableau = []
    for x in word:
        for row in tableau:
            i = bisect_right(row, x)
            if i == len(row):
                row.append(x)
                break
            row[i], x = x, row[i]
        else:
            tableau.append([x])
    return tuple(map(len, tableau))


def word_masses(n, weights):
    masses = Counter()
    for word in product(range(len(weights)), repeat=n):
        masses[rsk(word)] += prod(weights[i] for i in word)
    return masses


def cycle_operators(n, coeff):
    # n! times the polynomial in averaged cycle operators.
    operators = Counter()
    for j, d in coeff.items():
        weight = d * j * factorial(n - j)
        for support in combinations(range(n), j):
            for tail in permutations(support[1:]):
                cycle = (support[0], *tail)
                indices = list(range(n))
                for a, b in zip(cycle, (*cycle[1:], cycle[0])):
                    indices[a] = b
                operators[tuple(indices)] += weight
    return operators


def direct_moments(n, weights, coeff, scale):
    """Compute the diagonal and squared column norm in the word basis."""
    operators = cycle_operators(n, coeff)
    first = second = 0
    for word in product(range(len(weights)), repeat=n):
        column = Counter()
        for perm, entry in operators.items():
            column[tuple(word[i] for i in perm)] += entry
        mass = prod(weights[x] for x in word)
        first += mass * column[word]
        second += mass * sum(v * v for v in column.values())
    unit = Q(scale, factorial(n))
    return unit * first / sum(weights) ** n, unit**2 * second / sum(weights) ** n


def fixed_subsets(n, j, r):
    """Fixed r-subsets contain either every moved point or none of them."""

    def choose(t):
        return comb(n - j, t) if t >= 0 else 0

    return choose(r) + choose(r - j)


def subset_character(n, j, r):
    # The r-subset representation minus the (r-1)-subset representation.
    return fixed_subsets(n, j, r) - fixed_subsets(n, j, r - 1)


class Tests(unittest.TestCase):
    def test_characters(self):
        levels = tableau_levels(9)
        for n in range(1, len(levels)):
            for shape, dim in levels[n].items():
                for j in range(1, n + 1):
                    chi = sum(
                        ribbon_sign(cells(shape), cells(nu)) * count
                        for nu, count in levels[n - j].items()
                    )
                    self.assertEqual(c.cycle_ratio(n, shape, j), Q(chi, dim), (n, shape, j))

    def test_masses(self):
        for n, w in [(7, (2, 3, 1)), (5, (1, 1, 2, 3)), (6, (1, 1)), (5, (2, 1)), (7, (1,))]:
            self.assertEqual(dict(c._masses(n, w)), word_masses(n, w))
        for n in (1, 2, 11, 132, 260):
            for w in ((97, 3), (3, 97), (1, 1), (2, 2)):
                self.assertEqual(list(c._masses(n, w)), list(c._masses_general(n, w)))

    def test_direct_operator(self):
        cases = [
            (3, (1, 1, 1), c.Window(1, (1,)), {1: 1, 2: -1}),
            (5, (3, 2, 1), c.Window(3, (2,), Q(27, 5)), {3: 1, 5: -1}),
            (6, (3, 1), c.Window(3, (1, 2)), {3: 1, 4: -1, 5: -1, 6: 1}),
            (6, (2, 1), c.Window(3, (1, 1, 1)), {3: 1, 4: -3, 5: 3, 6: -1}),
        ]
        for n, w, window, coeff in cases:
            s = c.Block(window, n).moments(Q(x, sum(w)) for x in w)
            self.assertEqual((s.mean, s.second), direct_moments(n, w, coeff, window.scale))
            self.assertEqual(s.variance, s.second - s.mean**2)

    def test_beta_two_rows(self):
        scale = Q(16**16, 15**15) ** 4
        for n in (132, 260, 264):
            block = c.Block(c.beta(4, 16), n)
            for r in range(n // 2 + 1):
                shape = (n - r, r) if r else (n,)
                chi = sum(
                    (-1) ** t * comb(4, t) * subset_character(n, 124 + 2 * t, r)
                    for t in range(5)
                )
                self.assertEqual(block.score(shape), scale * chi / subset_character(n, 1, r))

        def coefficient(j):
            return sum(
                comb(4, t) * 2 ** (4 - t) * comb(128, j - 4 - t) for t in range(5) if j >= 4 + t
            )

        witness = scale * (coefficient(8) - coefficient(7)) / (comb(260, 8) - comb(260, 7))
        block = c.Block(c.beta(4, 16), 260)
        self.assertEqual(block.score((252, 8)), witness)
        self.assertEqual(block.score((2,) * 8 + (1,) * 244), -witness)
        self.assertTrue(Q("1.23263715") < witness < Q("1.23263716"))

    def test_inputs_and_zeros(self):
        window = c.Window(4, (1, 1, 2))
        self.assertEqual(window.coefficients(), {4: 1, 5: -2, 7: 2, 8: -1})
        block = c.Block(window, 8)
        pure = block.moments([1, 0, 0])
        self.assertEqual(pure, c.Moments(1, 0, 0, 0, 0, 0, (8,)))
        p = [Q(1, 2), Q(1, 4), Q(1, 4)]
        self.assertEqual(block.moments(p), block.moments([0, *p[::-1]]))
        self.assertEqual(block.score((1,) * 8), 0)
        self.assertEqual(c.Block(c.Window(4, (1, 1, 1)), 8).score((1,) * 8), -8)
        # This odd/even mixture need not change by a single sign under transpose.
        for invalid in ([1.0], [True], [-1, 2], [0], [], [1, 1]):
            with self.assertRaises(ValueError):
                block.moments(invalid)
        for invalid in ([8.0], [True, 7], [5, 2], [4, 4, 0], [3, 5], []):
            with self.assertRaises(ValueError):
                block.score(invalid)
        for invalid in (0, -1, True, 1.0):
            with self.assertRaises(ValueError):
                c.Window(invalid, (1,))
        with self.assertRaises(ValueError):
            c.Window(1, (1,), 1.0)
        with self.assertRaises(ValueError):
            block.moments(p, max_shapes=4)
        self.assertEqual(c.enclosure(Q(-1, 3), 3), ["-0.334", "-0.333"])
        self.assertEqual(c.enclosure(Q(1, 4), 2), ["0.25", "0.25"])

    def test_common_factors(self):
        # n exceeds twice the degree. For f(x)=x-x^2 one can count
        # ordered pairs of swaps using the diagonal, overlap and disjoint cases.
        n = 25
        p = (Q(1, 2), Q(1, 3), Q(1, 6))
        p2, p3 = (sum(x**j for x in p) for j in (2, 3))
        data = c.Block(c.Window(1, (1,)), n).moments(p)
        second_swap = (1 + 2 * (n - 2) * p3 + comb(n - 2, 2) * p2**2) / comb(n, 2)
        self.assertEqual(data.mean, 1 - p2)
        self.assertEqual(data.second, 1 - 2 * p2 + second_swap)
        self.assertEqual(data.derivative_variance, 4 * (p3 - p2**2))

    def test_cli(self):
        def run(args):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                c.main(args.split())
            return json.loads(buf.getvalue())

        s = run("score --beta 4 16 --n 260 --shape 252 8 --exact")["score"]
        self.assertEqual(
            Q(*(int(h, 16) for h in s["ratio_hex"])),
            c.Block(c.beta(4, 16), 260).score([252, 8]),
        )
        s = run("moments --window 3 1 2 --scale 7/3 --n 7 --spectrum .50 1/4 0.25 --digits 12")
        self.assertEqual(s["spectrum"], ["1/2", "1/4", "1/4"])
        score = "score --beta 4 16 --n 132 --shape 128 4"
        moments = "moments --window 4 2 --n 7 --spectrum "
        bad = [
            score + " --scale 1",
            score + " --n=132",
            score + " --shape 132",
            score + " --window 10 2",
            score + " --spectrum 1",
            score + " --digits 0",
            score + " --digits 1001",
            score.replace("132", "131"),
            score.replace("--beta", "--be"),
            "score --window 2 --shape 4 --n 4",
            "score --window 1 2 --shape 4 --n 4",
            "score --window 2 1 --scale 0 --shape 4 --n 4",
            "score --beta 2 1 --shape 7 --n 7",
            "moments --window 4 2 --n 7",
            moments + "1/3 1/3",
            moments + "0.6 0.5",
            moments + "0.4 0.6 --max-shapes 3",
            moments + "1e0",
            moments + "nan",
            moments + "1/0",
            moments + "1,0",
            moments + "1_0/10",
        ]
        for cmd in bad:
            buf = io.StringIO()
            with contextlib.redirect_stderr(buf), self.assertRaises(SystemExit) as exc:
                run(cmd)
            self.assertEqual(exc.exception.code, 2)
            self.assertIn("error:", buf.getvalue())


if __name__ == "__main__":
    unittest.main(verbosity=2)
