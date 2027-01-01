"""Enclose the flat law, the control matrix, and all plotted coordinates."""

from math import isqrt
from certify import Box, F, box, bracket, check, log, records


def root(x):
    """Enclose a nonnegative square root on a dyadic grid."""
    v = box(x)
    check(v.lo >= 0, "negative radicand")
    scale = 1 << 140
    lo = isqrt((v.lo * scale**2) // 1)
    hi = isqrt((v.hi * scale**2) // 1) + 1
    return Box(F(lo, scale), F(hi, scale))


def atanh(x):
    z = box(x)
    return log((1 + z) / (1 - z)) / 2


def law(r, v):
    r, v = F(r), F(v)
    check(0 < r < 1 and v > 0 and r * r + v * v == 1, "Pythagorean input")
    height = atanh(v)
    equation = lambda a: a * atanh(a / v) - height
    a = bracket(equation, 0, v * F(1023, 1024), 94)
    b = r / root(1 - a * a)
    check(0 < a.lo < a.hi < v and r < b.lo < b.hi < 1, "calibration")
    p = r / (1 + v)
    s = root((1 - a) / (1 + a))
    check(0 < p < s.lo and s.hi < 1, "disk coordinates")
    d = -log((s - p) / (1 - s * p))
    c = -log((s + p) / (1 + s * p))
    check(d.lo > c.hi > c.lo > 0, "two independent changes")
    det = d * d - c * c
    check(det.lo > 0, "positive determinant")
    # The two endpoint changes together reproduce the balancing equation.
    residual = (d + c) * a / 2 - height
    check(residual.lo <= 0 <= residual.hi and residual.hi - residual.lo < F(1, 10**21),
          "balance identity")
    data = {"r": str(r), "v": str(v), "alpha": a.rounded(9),
            "b": b.rounded(9), "D": d.rounded(9), "C": c.rounded(9),
            "determinant": det.rounded(9)}
    return data, a, b


def coordinates():
    """Use x in [r,1] on each side of the singular point. Reflect to the left."""
    r, v = F(3, 5), F(4, 5)
    _, a, b = law(r, v)
    parts = [[], []]
    for dx in range(401):
        x = r + F(dx, 1000)
        u = root(1 - (r / x) ** 2)
        y = atanh(u) + a / 2 * log(abs((u - a) / (u + a)))
        if dx in (0, 400):
            check(y.lo <= 0 <= y.hi, "equal maxima")
        else:
            check(y.hi < 0, "gap value")
        if dx % 5 == 0 or abs(b - x).lo < F(1, 32):
            j = int(x > b.hi)
            parts[j].append([Box(x).rounded(3), y.rounded(6)])
    check(parts[0] and parts[1], "two sides")
    check(F(parts[0][-1][1]) < F(-3, 2) and F(parts[1][0][1]) < F(-3, 2),
          "plotting range")
    lines = [r"\def\sitepoint{" + b.rounded(9) + "}",
             r"\def\atommass{" + (a / 2).rounded(6) + "}"]
    for keys, values in zip(("beforepole", "afterpole"), parts):
        lines.append(r"\def" + chr(92) + keys + "{")
        for j in range(0, len(values), 4):
            lines.append(" ".join(f"({x},{y})" for x, y in values[j:j + 4]))
        lines.append("}")
    return parts, "\n".join(lines)


def table(rows):
    lines = [r"\begin{tabular}{r r r r r r}", r"\toprule",
             r"$r$ & $\alpha$ & $b$ & $D$ & $C$ & $D^2-C^2$ \\", r"\midrule"]
    for row in rows:
        prefix = "$" + row["r"] + "$"
        lines.append(" & ".join([prefix, *(row[k] for k in
            ("alpha", "b", "D", "C", "determinant"))]) + r" \\")
    return "\n".join([*lines, r"\bottomrule", r"\end{tabular}"])


def main():
    rows = []
    for p, q, d in ((8, 15, 17), (3, 4, 5), (20, 21, 29), (4, 3, 5),
                    (12, 5, 13)):
        row, _, _ = law(F(p, d), F(q, d))
        rows.append(row)
        print("radius", row["r"], "site", row["b"], "determinant", row["determinant"])
    parts, curve = coordinates()
    print("calibrated curve", sum(map(len, parts)), "points from 401 checked values")
    records(__doc__, "laws.json", {"laws": rows, "right_half": parts},
            {"law-table.tex": table(rows), "curve-data.tex": curve})


if __name__ == "__main__":
    main()
