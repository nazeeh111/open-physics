"""Check the plotted cubic example and the lower family using exact arithmetic.

The plot coordinates are rounded for display. No sampled maximum is used in the
algebraic checks. Run with --write to regenerate example-paths.tex.
"""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path


def require(test, case):
    if not test:
        raise ArithmeticError(case)


def exact():
    # For b = 6^(1/5), the negative-side maxima are b^(d+1)*d^d /
    # ((1+b)*(d+1)^(d+1)) with d=2 and d=5. Bound b above by 3/2.
    require(Fraction(3, 2) ** 5 > 6, "upper root bound")
    for d in (2, 5):
        upper = Fraction(3, 2) ** (d + 1) * d**d / (2 * (d + 1) ** (d + 1))
        require(upper < 1, ("interior maximum", d))
    # Exact comparisons of the lower exponents at odd and even widths.
    tests = 0
    for k in range(2, 129):
        for cap in range(1, 65):
            r = k // 2
            t = Fraction(k * cap, r)
            require(t >= 2 * cap and r * (k-r) == k*k // 4, (k, cap))
            exponent = cap * (k-r) / (t - 1)
            require(exponent >= Fraction(k*k//4, k), (k, cap))
            tests += 1
    print("Both cubic-example interior maxima are below one.")
    print("Exact exponent comparisons", tests)


def paths():
    b = 6 ** .2
    pts = [[], [], []]
    for j in range(401):
        t = j / 400
        z = abs((1 + b)*t - b)
        f, g = t*z*z, z**3
        for row, value in zip(pts, (f, g, f*g), strict=True):
            row.append(f"({32+357*t:.4f},{21+31*value:.4f})")
    result = []
    for style, data in zip(("pCurve", "pDash", "pInk,line width=.85pt,densely dotted"), pts, strict=True):
        result.append(r"\draw[" + style + "] plot coordinates {")
        result.extend(" ".join(data[i:i+5]) for i in range(0, len(data), 5))
        result.append("};")
    return "\n".join(result)+"\n"


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    exact()
    root = Path(__file__).resolve().parent.parent
    if root.name == "anc":
        root = root.parent
    target = root / "example-paths.tex"
    if args.write:
        target.write_text(paths())
    require(target.read_text() == paths(), "example plot data differ")
    print("Three checked curves with 401 points each.")
