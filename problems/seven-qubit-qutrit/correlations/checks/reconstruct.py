"""Recover the positive multipliers from the printed directions alone.

No rank choices, dual values, search software or floating point arithmetic.
When run with --compare, also compare with the cleared integer solution.
"""

import argparse
import json
import re
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from moments import N, PAIR, SINGLE, UNIT, ZERO, equations, require, lin, form
from verify import row


def directions():
    folder = (
        HERE.parent if (HERE.parent / "directions.tex").exists() else HERE.parents[1]
    )
    lines = (folder / "directions.tex").read_text().splitlines()
    for s in lines:
        m = re.fullmatch(r"\\GramRow\{([ab])(\d)(\d)\}\{([^}]+)\}\{([^}]+)\}", s)
        require(m, "direction table syntax")
        r, k = int(m[2]), int(m[3])

        def parse(part):
            if part == "*":
                return []
            v = list(map(int, part.split(",")))
            require(len(v) <= r - 2 * k + 1, "too many entries")
            return v + [0] * (r - 2 * k + 1 - len(v))

        yield [[m[1], r, k], parse(m[4]), parse(m[5])]
    yield from (
        ["D", -1, 0],
        ["D", -1, 2],
        ["D", 1, 0],
        ["D", 1, 1],
        ["T", -1],
        ["U", -420, -223],
        ["U", -105, -52],
    )


def quotient():
    # Each original coordinate as a rational combination of free coordinates.
    pivots = equations()
    free = sorted(set(range(N)) - set(pivots))
    v = {j: tuple(int(j == k) for k in free) for j in free}
    for j in sorted(pivots, reverse=True):
        p = pivots[j]
        v[j] = tuple(
            -Fraction(sum(p[k] * v[k][l] for k in range(j + 1, N) if p[k]), p[j])
            for l in range(len(free))
        )
    return [tuple(v[j][l] for j in range(N)) for l in range(len(free))]


def solve(columns):
    # In fixed order, reduce the 37 directions, then the target.
    basis = {}
    n = len(columns) - 1
    for j, col in enumerate(columns):
        w = list(col)
        coeff = [Fraction(int(i == j)) for i in range(n + 1)]
        for i, (v, c) in sorted(basis.items()):
            if w[i]:
                a = w[i]
                w = [x - a * y for x, y in zip(w, v)]
                coeff = [x - a * y for x, y in zip(coeff, c)]
        if j == n:
            require(not any(w) and coeff[-1] == 1, "inconsistent system")
            return [-s for s in coeff[:-1]]
        require(any(w), "dependent columns")
        k = next(i for i, c in enumerate(w) if c)
        basis[k] = [Fraction(x, w[k]) for x in w], [x / w[k] for x in coeff]


def recover():
    keys = list(directions())
    require(len(keys) == 36, "certificate length")
    q = quotient()
    require(len(q) == 19, "quotient dimension")
    raw = [row(*args) for args in keys]
    raw.append((lin((-1, PAIR)), ZERO, UNIT))
    raw.append((ZERO, lin((-10000, SINGLE)), lin((3333, UNIT))))
    columns = [
        [sum(a * b for a, b in zip(v, e) if a and b) for v in triple for e in q]
        for triple in raw
    ]
    weights = solve(columns)
    require(
        len(weights) == 37 and min(weights) > 0 and weights[-1] < 3333, "solution signs"
    )
    c = weights[-1]
    require(1389 < c < 1390, "coefficient interval")
    x = [3, 0, -1, 0]
    require(form(("a", 7, 2), x, x)[0] == 41472, "worked example")
    print("The 57 by 37 system is consistent and has rank 37.")
    print("All 36 multipliers are positive, with 1389 < c < 1390.")
    return keys, weights


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--compare", action="store_true", help="compare to the integer file"
    )
    args = parser.parse_args()
    keys, solution = recover()
    if args.compare:
        c = json.loads((HERE / "proof.json").read_bytes())
        g, h, k = c["coefficients"]
        rows = c["tests"]
        require([t[1:] for t in rows] == keys, "directions mismatch")
        require(
            [Fraction(t[0] * 10000, h) for t in rows] == solution[:-1],
            "multiplier mismatch",
        )
        require(
            Fraction(g * 10000, h) == solution[-1] and 10000 * (g + k) == 3333 * h,
            "target mismatch",
        )
        require(gcd(g, h, k, *(t[0] for t in rows)) == 1, "integer factors")
        print("The printed directions reconstruct the supplied integer solution.")


if __name__ == "__main__":
    main()
