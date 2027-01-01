"""Independent scalar checks of the figures and the endpoint loss weights.

Run with Python 3.11 or newer. The position audit uses decimal logarithms.
All payoff, cost, count and averaging comparisons use exact rational arithmetic.
"""

import re
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from itertools import product
from pathlib import Path


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def one_end(k, c):
    return Q(sum(max(r, 2 * c if r >= c else 0) for r in range(k)), 2 * k)


def two_ends(k, c, d):
    return Q(
        sum(max(r, 2 * c if r >= c else 0, 2 * d if r >= d else 0) for r in range(k)),
        2 * k,
    )


def thresholds():
    require(one_end(12, 8) * 24 == 92, "right panel")
    require(two_ends(12, 6, 9) * 24 == 105, "left panel")
    h = 0
    for k in range(2, 192):
        r = k // 2
        for q, s in product([1, 2, 3, 17, 2**36], range(k)):
            n = k * q + s
            N = Q(n - r, r)
            cost = (k - r) * q + max(s - r, 0)
            require(
                N >= q and cost / N >= Q((k * k) // 4, k) and N + 1 >= 2 * q, (k, q, s)
            )
            h += 1
    print("two-location lower bounds", h)
    print("width twelve total heights", 105, 92)


def plotted():
    root = Path(__file__).resolve().parent.parent
    if root.name == "anc":
        root = root.parent
    text = (root / "figure-powers.tex").read_text(encoding="utf-8")
    widths = [2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 24, 32, 48, 64, 96, 128]
    lines = [
        m
        for m in re.findall(r"\\draw\[[^\]]+\] ([^;]+);", text)
        if m.count("--") >= len(widths) - 1
    ]
    require(len(lines) == 3, "curve count")
    with localcontext() as ctx:
        ctx.prec = 36
        for row, line in enumerate(lines):
            pts = [tuple(map(D, p)) for p in re.findall(r"\(([\d.]+),([\d.]+)\)", line)]
            require(len(pts) == len(widths), "point count")
            for k, (x, y) in zip(widths, pts):
                cx = D(31) + D(56) * (D(k) / 2).ln() / D(2).ln()
                if row == 0:
                    rate = (
                        max(two_ends(k, a, b) for b in range(k) for a in range(b + 1))
                        / k
                    )
                elif row == 1:
                    rate = max(one_end(k, a) for a in range(k)) / k
                else:
                    rate = Q(k * k // 4, k * k)
                cy = D(16) + D(480) * (
                    D(rate.numerator) / D(rate.denominator) - D(".2")
                )
                require(
                    max(abs(cx - x), abs(cy - y)) <= D(".00050001"), (k, x, y, cx, cy)
                )
    print("curve positions within 0.000501 pt", len(lines) * len(widths))


def weights():
    # Test every small nonnegative split of B+J losses separately.
    # The affine combination excess is exactly (p-rho)J/B in magnitude.
    trials = 0
    for B, J, n in product(range(1, 9), range(12), range(1, 9)):
        for count, loss in product(range(n + 1), range(B + J + 1)):
            rho = Q(count, n)
            p = Q(loss, B + J)
            balanced = Q(loss, B) - rho * Q(B + J, B)
            require(abs(p - rho - balanced) <= Q(J, B), "endpoint weight bound")
            trials += 1
    print("endpoint loss weights", trials)


thresholds()
plotted()
weights()
