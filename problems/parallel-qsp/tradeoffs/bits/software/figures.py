"""Rational checks and plot coordinates for the examples in the paper."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import prod

from spectrum import design


def require(cond, what):
    if not cond:
        raise ArithmeticError(what)


def signals(x):
    y = 1 - x
    t = x * y
    separated = t**2 * (4 - 16 * t + 9 * t * t) / 16
    paired = (1 - 5 * t + 5 * t**2) * (t + 5 * t**2)
    target = 16 * t**2 * (4 - 20 * t + 21 * t * t - 2 * t**3)
    masses = (x, y)
    direct = prod(sum(z**3 * (1 + sign * z) ** 2 / 4 for z in masses) for sign in (1, -1))
    other = sum(z**5 for z in masses) * sum(z * (1 - z**2) ** 2 for z in masses)
    truth = sum(z * z * (4 * z * z * (1 - z * z)) ** 2 for z in masses)
    require(
        (separated, paired, target) == (direct, other, truth), "local effect or target mismatch"
    )
    return separated, paired, target


def binary():
    a, b = Q("0.84576249"), Q("0.84576250")
    p, s, t = signals(Q(1, 2))
    require((p, s, t) == (Q(9, 4096), Q(9, 256), Q(9, 32)), "two equal masses")
    require(signals(a)[0] > p > signals(b)[0], "unmatched probability")
    left, right = b * (1 - b), a * (1 - a)
    # Enclose every possible x in the rational bracket, without derivative signs.
    low = 16 * left**2 * (4 - 20 * right + 21 * left**2 - 2 * right**3)
    high = 16 * right**2 * (4 - 20 * left + 21 * right**2 - 2 * left**3)
    require(Q("0.47482") < low < high < Q("0.47483"), "target bracket")
    low = (1 - 5 * right + 5 * left**2) * (left + 5 * left**2)
    high = (1 - 5 * left + 5 * right**2) * (right + 5 * right**2)
    require(Q("0.09329") < low < high < Q("0.09330"), "paired probability")
    return a


def signed_counts():
    left = (40, 20, 20, 10, 10)
    right = (30, 30, 15, 15, 5, 5)
    require(sum(left) == sum(right) == 100, "trace")
    for j in range(1, 51):
        delta = sum(v >= j for v in left) - sum(v >= j for v in right)
        expected = (
            0
            if j > 40
            else 1
            if j > 30
            else -1
            if j > 20
            else 1
            if j > 15
            else -1
            if j > 10
            else 1
            if j > 5
            else -1
        )
        require(delta == expected, "signed count")


def menu():
    require(
        set(design(6))
        == {
            (1, 0),
            (0, 2),
            (1, 1),
            (2, 0),
            (0, 3),
            (1, 2),
            (2, 1),
            (3, 0),
            (1, 3),
            (2, 2),
            (2, 3),
            (3, 2),
            (3, 3),
        },
        "width six design",
    )
    for k in range(6, 202, 2):
        m = k // 2
        rows = design(k)
        require(len(rows) == len(set(rows)) == 2 * k + 1, "cardinality")
        require(
            all(0 <= a <= m and 0 <= b <= m and 0 < a + b <= k for a, b in rows), "feasibility"
        )


def dec(z):
    units = round(z * 10**6)
    return f"{units // 10**6}.{units % 10**6:06d}"


def curve(cmd, pts):
    lines = [r"\newcommand{\%s}{%%" % cmd]
    for start in range(0, len(pts), 4):
        lines.append(" ".join(f"({dec(x)},{dec(y)})" for x, y in pts[start : start + 4]))
    return "\n".join(lines) + "}\n"


def profiles():
    other = binary()
    xx = sorted([Q(j, 200) for j in range(100, 201)] + [other])
    out = "% Coordinates rounded to six decimal places by figures.py.\n"
    for i, lab, scale in ((0, "Separated", 1000), (1, "Paired", 100)):
        data = [(x, scale * signals(x)[i]) for x in xx]
        out += curve("bit" + lab, data)
    data = [(Q(j, 120), (Q(j, 120) / Q(5, 6)) ** 5 * (6 - Q(j, 20))) for j in range(121)]
    require(max(data, key=lambda xy: xy[1]) == (Q(5, 6), 1), "normalized product")
    return out + curve("bitDominant", data)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--plot", action="store_true", help="write TeX coordinates on stdout")
    args = p.parse_args()
    signed_counts()
    menu()
    tex = profiles()
    if args.plot:
        print(tex, end="")
    else:
        print("Binary example bracketed and 102 spectra checked against direct effects.")
        print("Verified the count switches and 98 designs for even widths 6 through 200.")
        print("Rebuilt 325 plotted points. Use --plot for the TeX source.")
