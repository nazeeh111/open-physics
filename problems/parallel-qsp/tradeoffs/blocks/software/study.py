"""Recreate the exact charge table and the numerical coordinates of the curves."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb
from pathlib import Path

import variance_check as variance
from block_check import BEST, QDEG, TAU2, K, L, N, P, choose, require

BASE = Path(__file__).resolve().parents[1]


def maximum(n):
    """Short list in the scalar comparison, evaluated via both coefficient formulas."""
    require(N <= n <= QDEG * L // 3, "unproved block length")
    last = 0
    best, witness = Q(0), None
    for i in range((3 * n - 1) // QDEG + 1):
        c = sum(comb(4, t) * 2 ** (4 - t) * choose(n - N, i - 4 - t) for t in range(5))
        cross = sum((-1) ** t * comb(4, t) * choose(n - N + 2 * t, i) for t in range(5))
        require(c == cross, (n, i))
        dim = comb(n, i) - choose(n, i - 1)
        y = Q(abs(c - last), dim)
        if y > best:
            best, witness = y, i
        last = c
    return best / P**K, witness


def decimal(number, places):
    scale = 10**places
    v = round(number * scale)
    return f"{v // scale}.{v % scale:0{places}d}"


def plot(style, points):
    coords = [f"({decimal(x, 4)},{decimal(y, 4)})" for x, y in points]
    lines = [" ".join(coords[j : j + 5]) for j in range(0, len(coords), 5)]
    return r"\draw[" + style + "] plot coordinates {\n" + "\n".join(lines) + "\n};\n"


def range_files():
    rows = ["n,second_row,bound_numerator,bound_denominator,charge_rounded"]
    limits = []
    finite = []
    detail = []
    winner = None
    for n in range(N, QDEG * L // 3 + 1):
        bound, i = maximum(n)
        charge = n * bound**2
        if winner is None or charge < winner[0]:
            winner = charge, n, i
        rows.append(f"{n},{i},{bound.numerator},{bound.denominator},{decimal(charge, 10)}")
        if 159 <= n <= 627:
            c = Q(n, N)
            x = Q(6) * (c - Q(6, 5)) / (Q(19, 4) - Q(6, 5))
            y = Q(7, 10) * (charge / (N * TAU2) - 3)
            require(0 <= x <= 6 and 0 <= y <= Q(7, 2), ("finite limits", n))
            finite.append((x, y))
            limits.append((x, Q(7, 10) * (c**2 / (c - 1) - 3)))
        if 230 <= n <= 300:
            x = Q(6, 70) * (n - 230)
            y = Q(7, 48) * (charge - 393)
            require(0 <= y <= Q(7, 2), ("detail limits", n))
            detail.append((x, y))
    require(winner[1:] == (BEST, 8), winner)
    i, j = detail[BEST - 230]
    mark = r"\fill[pTeal] (" + decimal(i, 4) + "," + decimal(j, 4) + ") circle (2.2pt);\n"
    return {
        "cases/range.csv": "\n".join(rows) + "\n",
        "range-left.tex": plot("pCurve", finite) + plot("pDash", limits),
        "range-right.tex": plot("pCurve", detail) + mark,
    }


def homogeneous(poly, den, v):
    """Sum c_i v^i (1-v)^(n-i) by combining adjacent homogeneous sums."""
    n = len(poly) - 1
    a, b = v.numerator, v.denominator
    row = list(poly)
    power = 1
    x, y = a, b - a
    while len(row) > 1:
        # A final short right chunk may have fewer than "power" entries.
        out = []
        for j in range(0, len(row) - 1, 2):
            d = min(power, len(poly) - (j + 1) * power)
            z = y if d == power else (b - a) ** d
            out.append(z * row[j] + x * row[j + 1])
        if len(row) % 2:
            out.append(row[-1])
        row = out
        power *= 2
        x, y = x * x, y * y
    return Q(row[0], den * b**n)


def variance_files():
    nums, den = variance.integers(variance.coefficients())
    rows = ["v,scaled_variance_rounded,derivative_variance_rounded"]
    poly = [comb(variance.N, r) * x for r, x in enumerate(nums)]
    G = []
    V = []
    for i in range(401):
        v = Q(i, 4000)
        g = homogeneous(poly, den, v)
        if i in (0, 1, 200, 400):
            require(g == variance.evaluate(v, nums, den)[0], ("homogeneous evaluation", i))
        risk = v * (1 - v) * (variance.slope(v) - variance.slope(1 - v)) ** 2
        require(0 <= risk <= g <= 46, ("variance plot", i))
        rows.append(f"{decimal(v, 5)},{decimal(g, 12)},{decimal(risk, 12)}")
        G.append((125 * v, g / 12))
        V.append((125 * v, risk / 12))
    return {
        "cases/variance.csv": "\n".join(rows) + "\n",
        "variance-curves.tex": plot("pCurve", G) + plot("pDash", V),
    }


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--write", action="store_true", help="regenerate plots and tables in a source checkout"
    )
    args = parser.parse_args()
    tex_root = BASE if (BASE / "blocks.tex").is_file() else BASE.parent
    if args.write and tex_root != BASE:
        raise ValueError("regenerate only in a source checkout")
    for name, data in (range_files() | variance_files()).items():
        dest = (tex_root if name.endswith(".tex") else BASE) / name
        if args.write:
            dest.write_text(data, encoding="ascii")
        require(dest.read_text(encoding="ascii") == data, name)
        print("Verified", name)
    print("530 exact ranges and 401 exact evaluations of both variance curves.")


if __name__ == "__main__":
    main()
