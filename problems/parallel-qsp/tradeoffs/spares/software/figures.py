"""Recompute the tables and the drawing data in the companion LaTeX sources.

The examples use exact interval certificates. Decimal and elementary
floating-point evaluations are used for plotting only.
"""

from argparse import ArgumentParser
from csv import DictReader
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from math import erf, exp, pi, sqrt, log10
from pathlib import Path

from first import exact, first
from slope import slope
from threshold import require, bracket

BASE = Path(__file__).resolve().parent.parent
TEX = BASE.parent if BASE.name == "anc" else BASE


def quartic(d):
    if d <= 1/12:
        return 9 - 35*d
    if d <= 4/27:
        t = sqrt(27*d/4)
        return 5 - d - 2*t + 2/t
    lo, hi = 1/3, 1/2
    for _ in range(70):
        r = (lo+hi)/2
        if 2*r*r*(1-r)**2 < d*(1-3*r*r):
            lo = r
        else:
            hi = r
    r = (lo+hi)/2
    return 1-d + 8*(1-2*r)/(1-3*r*r)


def gaussian(lam):
    # E |lambda_+ - scale * G|, G standard normal.
    rho = 3-2*sqrt(2)
    scale = 2**(-1.25) * (1-rho**2)/2
    lam = max(0, lam)
    z = lam / (scale*sqrt(2))
    return lam*erf(z) + scale*sqrt(2/pi)*exp(-z*z)


def finite(k, j):
    # Down-round the tolerance, and prove exact optimality by the median test.
    with localcontext() as context:
        context.prec = 70
        n = 2*(k+1)
        rho = 3 - 2*D(2).sqrt()
        z = rho/2 - D(j)/100/D(n).sqrt()
        delta = Q(int(z * (1 << 60)), 1 << 60)
        v = exact(k, 1, delta) - Q(1, 2)
        value = 2*D(n).sqrt() * D(v.numerator) / D(v.denominator) / (1+D(2).sqrt())**n
        return float(value)


def coords(key, points):
    lines = [r"\def\sp" + key + "{%"]
    for x, y in points:
        lines.append(f"({x:.7f},{y:.7f})")
    lines.extend(["}", ""])
    return "\n".join(lines)


def drawings():
    data = coords("Quartic", [(j/400, quartic(j/400)) for j in range(201)])
    data += coords("Limit", [(j/200, gaussian(j/200)) for j in range(-40, 121)])
    for k, key in ((64, "Small"), (512, "Large")):
        points = [(j/100, finite(k, j)) for j in range(5, 61, 5)]
        if k == 64:
            data += "\\def\\spSmall{%\n"
            for x, y in points:
                data += rf"\draw[pRust,line width=.72pt] ({x:.7f},{y:.7f}) circle(2.4pt);" + "\n"
            data += "}\n"
        else:
            data += coords(key, points)
    points = []
    for s in range(1, 6):
        for j in range(1, s+1):
            d, z = bracket(s, j, 45)
            require(z-d <= Q(1, 1 << 45), "threshold")
            points.append((log10(float(d)), s))
    data += coords("Levels", points)
    return data


def rounded(v, precision):
    g = 10**precision
    n = (2 * v.numerator * g + v.denominator) // (2 * v.denominator)
    a, b = divmod(n, g)
    return str(a) + (("." + str(b).zfill(precision)) if precision else "")


def printed():
    out = [r"\def\spExamples{%"]
    with (BASE / "cases/results.csv").open(encoding="ascii") as f:
        rows = list(DictReader(f))
    for target, k, digits in (("Chebyshev", 4, 3), ("Chebyshev", 8, 1),
                              ("Chebyshev", 12, 1), ("window", 4, 3), ("filter", 8, 3)):
        selected = [r for r in rows if r["case"] == target and int(r["k"]) == k]
        require([int(r["spares"]) for r in selected] == [0, 1, 2, 3], "row order")
        label = (r"$T_{" + str(k) + "}^2$") if target == "Chebyshev" else target.title()
        cols = []
        for r in selected:
            a = rounded(Q(r["lower"]), digits)
            b = rounded(Q(r["upper"]), digits)
            require(a == b, "rounding")
            cols.append(a)
        out.append(label + " & " + " & ".join(cols) + r"\\")
    out.append("}")
    return "\n".join(out) + "\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    data = drawings() + printed()
    if args.emit:
        print(data, end="")
        return
    require(data == (TEX / "plot-data.tex").read_text(encoding="ascii"), "drawing data")
    require(slope(2, 1)[0] == Q(35, 3), "endpoint slope")
    require(first(2, 1)[0] == Q(1, 12), "initial threshold")
    print("Matched 401 plot coordinates, 20 table entries and both quartic endpoint calculations")


if __name__ == "__main__":
    main()
