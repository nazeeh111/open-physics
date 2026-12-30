"""Certify a symmetric four-peak family and rebuild its illustration.

Run python3 -BSO software/peaks.py. For a fresh plot file, redirect the
output of the same command with --plot. Uses Python's standard library.
The enclosures apply at the printed q for these inputs only. The absolute
extremum theorem for all inputs requires a sufficiently large degree.
"""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def bracket(q, bits=88):
    """Enclose z and xi=sqrt(1-1/q) z to a few units of 2^-bits."""
    scale = 1 << bits
    coef = (q - 1) ** (q - 1)
    den = q**q << (bits * (2 * q - 2))

    def allowed(a):
        return (scale * scale - a * a) * den >= coef * a ** (2 * q)

    a, b = 0, scale
    while b - a > 1:
        m = (a + b) // 2
        if allowed(m):
            a = m
        else:
            b = m
    require(0 < a < b < scale and allowed(a) and not allowed(b), "z bracket")
    c = isqrt((q - 1) * a * a // q)
    d = 1 + isqrt((q - 1) * b * b // q)
    require(
        q * c * c <= (q - 1) * a * a and (q - 1) * b * b < q * d * d and d - c <= 2,
        "xi bracket",
    )
    return tuple(Q(x, scale) for x in (a, b, c, d))


def outward(lo, hi, places):
    u = 10**places
    return lo * u // 1, -((-hi * u) // 1)


def examples():
    for q in (2, 3, 4, 8, 16, 32, 128, 1024):
        a, b, c, d = bracket(q)
        # k=4, radius between 1/2 and 1, so each slot must
        # have q-1 zero roots and one copy of either z or -z.
        scale = lambda t: ((1 + t) / (1 - t)) ** 2
        low, high = outward(scale(a), scale(b), 6)
        require(high - low <= 1 and 0 < c < d < a < b < 1, "order or precision")
        if q == 16:
            require((low, high) == (49561071639, 49561071640), "paper example")
            require(outward(a, b, 8) == (99105638, 99105639), "paper z")
            require(outward(c, d, 8) == (95958621, 95958622), "paper xi")
        print(
            q,
            "z x 10^8",
            outward(a, b, 8),
            "xi x 10^8",
            outward(c, d, 8),
            "cost x 10^6",
            (low, high),
        )


def number(v):
    return f"{v:.6f}"


def decimal(r):
    return Decimal(r.numerator) / Decimal(r.denominator)


def draw(xs, f, style):
    out = [r"\draw[" + style + "] plot coordinates {"]
    points = [f"({number(x)},{number(f(x))})" for x in xs]
    for i in range(0, len(points), 3):
        out.append("   " + " ".join(points[i : i + 3]))
    return "\n".join([*out, "};"])


def curve(q, xs, transform):
    a, b, c, d = bracket(q)
    z = decimal((a + b) / 2)
    xi = decimal((c + d) / 2)
    peaks = [-xi, xi] if q == 4 else [q * (1 - xi)]
    zeros = [-z, z] if q == 4 else [q * (1 - z)]

    def height(x):
        t = transform(x)
        return t ** (2 * q - 2) * abs(t * t - z * z) / (1 - z * z)

    return draw(sorted(set(xs + peaks + zeros)), height, "pCurve")


def plot():
    # Only the plot coordinates use rounded decimals.
    with localcontext() as ctx:
        ctx.prec = 46
        x = [Decimal(i) / 160 for i in range(-160, 161)]
        w = [Decimal(i) / 96 for i in range(193)]
        delta = Decimal("0.28")
        for _ in range(90):
            delta = (-1 - delta).exp()

        def limit(u):
            return (-2 * u).exp() * abs(1 - 2 * u / delta)

        return (
            "\n".join(
                [
                    "% Rounded drawing coordinates from software/peaks.py --plot.",
                    r"\newcommand{\fourwhole}{%",
                    curve(4, x, lambda t: t),
                    "}",
                    r"\newcommand{\fourside}{%",
                    curve(16, w, lambda t: 1 - t / 16),
                    "}",
                    r"\newcommand{\fourlimit}{%",
                    draw(sorted(set(w + [delta / 2, (1 + delta) / 2])), limit, "pDash"),
                    "}",
                ]
            )
            + "\n"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plot", action="store_true", help="print the TikZ curves")
    opts = parser.parse_args()
    if opts.plot:
        print(plot(), end="")
    else:
        examples()
        data = Path(__file__).resolve().parents[1] / "peak-grid.tex"
        if data.exists():
            require(data.read_text(encoding="utf-8") == plot(), "plot data changed")
            print("Plot data verified.")
        else:
            print("Plot data absent. Checked numerical examples only.")
