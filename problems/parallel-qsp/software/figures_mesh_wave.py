#!/usr/bin/env python3
"""Recreate vector figures from the sparse-mesh, Gaussian and cosine records."""

import csv
import itertools
from argparse import ArgumentParser
from math import asin, cos, floor, log10, pi, sqrt
from pathlib import Path

from mesh import angles
from mesh_check import check as check_mesh
from tone_check import filter_coefficients, response
from verify import certify_layers, coefficients, read, require

ROOT = Path(__file__).resolve().parent.parent
HEAD = r"""\begin{figure}[tbp]
\centering
\begin{tikzpicture}[x=1pt,y=1pt,font=\sffamily\footnotesize,
    text=ink,line cap=round,line join=round]"""
END = r"\end{tikzpicture}"


def node(x, y, text, opt=""):
    return rf"\node[{opt}] at ({x:.2f},{y:.2f}) {{{text}}};"


def line(x, y, a, b, opt="guide"):
    return rf"\draw[{opt}] ({x:.2f},{y:.2f})--({a:.2f},{b:.2f});"


def dot(x, y, color="ocean", size=2.2):
    return rf"\fill[{color}] ({x:.2f},{y:.2f}) circle ({size:.2f});"


def square(x, y, color="ember", r=2.6):
    return rf"\fill[{color}] ({x - r:.2f},{y - r:.2f}) rectangle ({x + r:.2f},{y + r:.2f});"


def bar(x, y, a, b, c):
    return rf"\fill[{c}] ({x:.2f},{y:.2f}) rectangle ({a:.2f},{b:.2f});"


def curve(points, opt):
    p = [f"({x:.3f},{y:.3f})" for x, y in points]
    return (
        r"\draw["
        + opt
        + "] plot coordinates {\n"
        + "\n".join(" ".join(p[i : i + 5]) for i in range(0, len(p), 5))
        + "};"
    )


def wrap(items, cap, tag):
    return "\n".join(
        [
            HEAD,
            *items,
            END,
            r"\caption{" + cap + "}",
            r"\label{fig:" + tag + "}",
            r"\end{figure}",
        ]
    )


def mesh():
    doc = read(ROOT / "meshes/entropy-28-2-0.json")
    B, z = certify_layers(coefficients(doc["polynomial"]), doc["roots"])
    scale, rows = check_mesh(doc)
    require(len(rows) == 29 and len(doc["blocks"][-1]["path"]) == 4, "example")
    g = rows[-1][1] / scale
    s = set(doc["blocks"][-1]["path"])

    def X(a):
        return 31 + 354 * a / pi

    def Y(h):
        return 42 + 107 * h

    f = [
        node(3, 175, r"\bfseries A mesh for an entropy polynomial", "anchor=west"),
        dot(234, 175, "stone"),
        node(239, 175, "Other roots", "anchor=west"),
        square(314, 175),
        node(319, 175, "Selected four", "anchor=west"),
        bar(31, 42, 385, Y(g), "ocean!5"),
    ]
    for y, t in ((0, "0"), (0.5, "0.5"), (1, "1")):
        f.extend(
            (line(31, Y(y), 385, Y(y)), node(26, Y(y), "$" + t + "$", "anchor=east"))
        )
    f.extend(
        (
            line(31, Y(g), 385, Y(g), "ocean,dashed"),
            node(389, Y(g), r"$g$", "anchor=west,text=ocean"),
            node(5, 95, r"Height $|b|$", "rotate=90"),
            line(31, 42, 385, 42, "leader"),
        )
    )
    selected = []
    for i, p in enumerate(z):
        a, h = angles(B, p)
        x, y = X(a), Y(h)
        if i in s:
            f.extend(
                (
                    line(x, 42, x, y, "ember!68,densely dashed"),
                    square(x, y),
                    square(x, 42, r=1.9),
                )
            )
            selected.append(x)
        else:
            f.append(dot(x, y, "stone", 1.95))
    for j, label in enumerate(("0", r"\pi/4", r"\pi/2", r"3\pi/4", r"\pi")):
        x = X(j * pi / 4)
        f.extend((line(x, 42, x, 39, "leader"), node(x, 32, "$" + label + "$")))
    pts = [31, *sorted(selected), 385]
    for i, (a, b) in enumerate(itertools.pairwise(pts)):
        f.extend(
            (
                line(a, 19, a, 12, "leader"),
                line(a, 15.5, b, 15.5, "hot" if i in (0, 4) else "leader"),
            )
        )
    f.extend(
        (
            line(385, 19, 385, 12, "leader"),
            node((pts[0] + pts[1]) / 2, 6, r"$g=0.8265\ldots$", "text=ember"),
            node(208, 6, r"Angle $\phi$"),
            node((pts[-2] + 385) / 2, 6, "Same gap", "text=ember"),
        )
    )
    return wrap(
        f,
        r"""Just four of the $28$ root representatives already give
the best spacing to the displayed precision. Height and gap
are measured in radians. The two outside gaps determine
the maximum in the displayed path. The remaining roots
still enter the factorization.""",
        "angular",
    )


def disk():
    g = [
        node(0, 156, r"\bfseries A\quad Average near the test", "anchor=west"),
        node(
            214, 156, r"\bfseries B\quad Find a cell with enough roots", "anchor=west"
        ),
        r"\fill[ocean!7] (86,78) circle (44);",
        r"\draw[ocean,dashed] (86,78) circle (44);",
        line(8, 78, 189, 78, "leader"),
        line(86, 78, 119, 107, "ocean,->"),
        node(97, 100, "$h$", "text=ocean"),
        dot(86, 78, "ink"),
        node(86, 67, r"$x$"),
        dot(67, 105, "ember"),
        dot(76, 92, "ember"),
        dot(103, 112, "ember"),
        dot(51, 87, "ember"),
        dot(119, 83, "ember"),
        line(65, 107, 40, 124, "leader"),
        node(39, 131, "Averaged", "text=ember"),
        dot(147, 123, "stone"),
        dot(166, 89, "stone"),
        dot(154, 81, "stone"),
        dot(42, 117, "stone"),
        dot(20, 98, "stone"),
        line(148, 124, 157, 131, "leader"),
        node(162, 138, "Unchanged", "text=stone"),
        line(203, 13, 203, 140, "guide"),
        node(98, 13, r"Only roots inside can change."),
        line(218, 87, 409, 87, "leader"),
        bar(251, 86, 377, 88, "ocean"),
        bar(288, 84, 326, 90, "ember"),
        line(288, 90, 239, 55),
        line(326, 90, 392, 55),
    ]
    for x, y in [
        (234, 94),
        (244, 89),
        (271, 90),
        (297, 91),
        (312, 89),
        (322, 91),
        (356, 92),
        (366, 90),
        (397, 94),
    ]:
        g.append(dot(x, y, "ember" if 288 <= x <= 326 else "stone", 1.9))
    g.extend(
        (
            r"\draw[ocean,dashed] (313,87) ++(-63,0) arc[start angle=180,end angle=0,x radius=63,y radius=51];",
            node(313, 114, r"Control the exterior"),
            node(313, 103, r"by a polynomial."),
            bar(239, 35, 392, 55, "ocean!6"),
            bar(290, 35, 307, 55, "ember!20"),
        )
    )
    for j in range(10):
        g.append(
            line(
                239 + j * 17, 35, 239 + j * 17, 55, "leader" if j in (3, 4) else "guide"
            )
        )
    for x, y in [
        (248, 42),
        (267, 46),
        (277, 50),
        (293, 41),
        (296, 49),
        (299, 44),
        (303, 51),
        (312, 45),
        (341, 46),
        (347, 42),
        (389, 44),
    ]:
        g.append(dot(x, y, "ember" if 290 <= x <= 307 else "stone", 1.8))
    g.extend(
        (
            node(312, 13, "Compare count with local curvature."),
            line(297, 34, 286, 26, "leader"),
        )
    )
    return wrap(
        g,
        r"""Two uses of locality, shown schematically.
A radial average preserves the exterior harmonic field.
The small cells are chosen where the number of available
roots also controls the effect of more distant roots.""",
        "disk",
    )


def movement():
    g = [
        node(2, 169, r"\bfseries Moving the signed count by two", "anchor=west"),
        line(200, 170, 220, 170, "hot"),
        node(222, 169, "Chosen path", "anchor=west"),
        bar(314, 165, 332, 174, "ocean!17"),
        node(335, 169, "Allowed values", "anchor=west"),
    ]

    def v(i):
        return 35 + 35 * i

    # The interval is constant on the unused fifth step.
    lower = [(v(i), 39 + 3 * min(i, 4) + 3 * max(i - 5, 0)) for i in range(11)]
    upper = [(x, 184 - y) for x, y in lower]
    g.extend(
        [
            r"\fill[ocean!14] "
            + "--".join(f"({x},{y})" for x, y in lower + upper[::-1])
            + "--cycle;",
            curve(lower, "ocean"),
            curve(upper, "ocean"),
        ]
    )
    for i in range(11):
        g.extend((line(v(i), 27, v(i), 150, "guide"), node(v(i), 19, str(i))))
    levels = [92, 104, 92, 80, 92, 92, 104, 92, 104, 92, 80]
    for i in range(10):
        g.append(line(v(i), levels[i], v(i + 1), levels[i + 1], "hot"))
    for i, t in enumerate(levels):
        g.append(dot(v(i), t, "ember", 2.4))
    g.extend(
        (
            node(209, 4, r"Depth, in equal steps"),
            node(16, 92, "Correction", "rotate=90"),
        )
    )
    return wrap(
        g,
        r"""How a correction can stay inside a moving interval.
The sloping pieces represent the two choices of direction.
The horizontal piece illustrates an unused step.
The interval is schematic. Both boundaries are fixed during the unused step.""",
        "move",
    )


def comb():
    m, p = 64, 256
    beta = sqrt(5) / 4
    alpha = sqrt(1 + 2 * beta)
    f = [
        node(
            0,
            226,
            r"\bfseries A\quad Gaussian weight and spectral response",
            "anchor=west",
        ),
        node(
            0, 112, r"\bfseries B\quad Why the equal division costs more", "anchor=west"
        ),
    ]

    def X(x):
        return 29 + 364 * x / 0.2

    def Y(x, o):
        return 17 + o + 78 * x

    a = [i / 2400 for i in range(481)]

    def env(x):
        return (1 - x * x / 2) ** (2 * p)

    def H(x):
        return env(x) * (1 + 4 * cos(m * asin(x)) ** 2) / 5

    def h(x, sign):
        return (1 - x * x / 2) ** p * (
            cos(m / 2 * asin(x)) ** 2 + sign * alpha * cos(m / 2 * asin(x)) + beta
        )

    c = read(ROOT / "combs/comb-64-256.json")
    peak = c["norms"]["witness"][1] / 2**40

    def first(x):
        return h(x, 1) / h(0, 1)

    def second(x):
        return h(x, -1) / h(peak, -1)

    for shift in (0, 115):
        for j, txt in enumerate(("0", "0.5", "1")):
            y = Y(j * 0.5, shift)
            f.extend((line(29, y, 393, y), node(25, y, "$" + txt + "$", "anchor=east")))
        for j, t in enumerate(["0", "0.05", "0.10", "0.15", "0.20"]):
            x = X(0.05 * j)
            f.extend(
                (
                    line(x, Y(0, shift), x, Y(1, shift)),
                    node(x, Y(0, shift) - 9, "$" + t + "$"),
                )
            )
    for fn, o, style in (
        (env, 115, "other"),
        (H, 115, "hot"),
        (first, 0, "other"),
        (second, 0, "hot"),
    ):
        f.append(curve([(X(x), Y(fn(x), o)) for x in a], style))
    for off, left, right in [
        (115, r"$V^{2p}$", r"$R$"),
        (0, r"Peaks at $0$", rf"Peaks near $ {peak:.3f}$"),
    ]:
        for j, name in enumerate((left, right)):
            y = 82 + off - j * 15
            f.extend(
                (
                    line(263, y, 284, y, ("other", "hot")[j]),
                    node(289, y, name, "anchor=west,fill=white,inner sep=2pt"),
                )
            )
    f.extend(
        (dot(29, Y(1, 0), "ocean"), square(X(peak), Y(1, 0)), node(407, 8, r"$x$"))
    )
    return wrap(
        f,
        r"""The filter at $m=64$, $p=256$. Panel B shows
squared magnitudes divided by their respective maxima for
the equal division in \eqref{splitbounds}. The two peaks occur at different arguments. Both factors of the optimal split peak at zero.
Only nonnegative inputs near zero are shown.""",
        "filter",
    )


def threshold(sigma):
    r = sqrt(max(0, 1 - (sigma / 2) ** 2))
    t = sqrt(max(0, 1 - (sigma / 4) ** 2))
    if t == 0:
        return 0

    def val(x):
        if x < 0 or x > t + 1e-14:
            return 0.0
        return x * x * (0.5 if x <= r + 1e-14 else 0.125)

    if r == 0:
        h = floor(1 / t)
        return h * t * t / 8 + val(1 - h * t)
    return max(
        i * r * r / 2 + j * t * t / 8 + val(1 - i * r - j * t)
        for i in range(floor(1 / r) + 1)
        for j in range(floor((1 - i * r) / t) + 1)
    )


def limits():
    f = [node(2, 197, r"\bfseries Two threads", "anchor=west")]

    def X(v):
        return 34 + 91 * v

    def Y(v):
        return 28 + 292 * v

    pts = [(X(i / 200), Y(threshold(i / 200))) for i in range(801)]
    f.extend(
        (
            bar(34, 28, 398, 174, "ocean!5"),
            r"\fill[ember!10] "
            + "--".join(f"({x:.3f},{y:.3f})" for x, y in pts[::2])
            + r"--(34,28)--cycle;",
        )
    )
    for i in range(6):
        h = Y(0.1 * i)
        f.extend((line(34, h, 398, h), node(30, h, f"{0.1 * i:g}", "anchor=east")))
    for i in range(5):
        x = X(i)
        f.extend((line(x, 28, x, 174), node(x, 18, str(i))))
    f.extend(
        (
            curve(pts, "ink,line width=1.5pt"),
            node(208, 3, r"Serial degree divided by frequency, $s/\omega$"),
            node(5, 104, r"Trace bias $\delta$", "rotate=90"),
            node(
                294,
                148,
                r"\bfseries One serial term suffices",
                "text=ocean,fill=ocean!5,inner sep=2pt",
            ),
            node(
                294,
                134,
                r"Squared amplitude of order one",
                "text=ocean,fill=ocean!5,inner sep=2pt",
            ),
            node(
                103,
                73,
                r"\bfseries Direct advantage",
                "text=ember,fill=ember!10,inner sep=2pt",
            ),
            node(
                103,
                59,
                r"Ratio of order $\omega$",
                "text=ember,fill=ember!10,inner sep=2pt",
            ),
        )
    )
    for v, offset in [(1, 11), (2, 11)]:
        y = Y(threshold(v))
        f.extend(
            (
                dot(X(v), y, "ink", 2.7),
                line(X(v), y, X(v) + 13, y + offset, "leader"),
                node(X(v) + 14, y + offset, rf"${threshold(v):.4f}$", "anchor=west"),
            )
        )
    return wrap(
        f,
        r"""The critical bias $B_2(\sigma)$ computed from
\eqref{threshold}. At a fixed limiting degree ratio $\sigma$,
a smaller allowed bias makes the mixture pay for high
frequencies. At a larger bias a single serial approximation
suffices. The boundary itself needs more information about
the degree sequence.""",
        "threshold",
    )


def spectrum():
    d = read(ROOT / "tones/tone-128.json")
    f, _ = filter_coefficients(128, d["even"])
    b = len(f) - 1
    a, z = response(f)
    data = [
        (2 * j + 1, float((q + (a[j + 1] if j + 1 < len(a) else 0)) / z))
        for j, q in enumerate(a)
    ]
    ymax = 0.06
    require(
        max(abs(t) for _, t in data[1:]) < ymax and round(data[0][1], 4) == 0.3327,
        "spectrum display scale",
    )
    sums = [
        sum(abs(t) for x, t in data if left < x <= right)
        for left, right in [(0, b), (b, 2 * b), (2 * b, 4 * b + 1)]
    ]

    def X(x):
        return 36 + 354 * x / 560

    def Y(t):
        return 79 + t * 57 / ymax

    g = [
        node(
            0, 163, r"\bfseries Where the serial caps cut the spectrum", "anchor=west"
        ),
        bar(X(0), 22, X(b), 136, "ocean!6"),
        bar(X(b), 22, X(2 * b), 136, "ocean!13"),
        bar(X(2 * b), 22, X(560), 136, "ember!7"),
    ]
    for u in (-1, 0, 1):
        v = ymax * u
        g.extend(
            (
                line(36, Y(v), 390, Y(v), "leader" if u == 0 else "guide"),
                node(33, Y(v), f"${v:.3f}$", "anchor=east"),
            )
        )
    for x, t in data:
        if 1 < x <= 560:
            g.append(
                line(
                    X(x),
                    Y(0),
                    X(x),
                    Y(t),
                    "draw="
                    + ("ocean" if x <= 2 * b else "ember")
                    + ",line width=.84pt",
                )
            )
    for i, txt in ((b, r"$b$"), (2 * b, r"$2b$")):
        g.extend((line(X(i), 22, X(i), 136, "stone,dashed"), node(X(i), 144, txt)))
    for t in [0, b, 2 * b, 512]:
        g.append(node(X(t), 14, str(t)))
    g.extend(
        (
            node(217, 1, "Chebyshev degree"),
            node(353, 144, "Above both", "text=ember"),
            node(55, -15, "Absolute sum", r"anchor=east,font=\sffamily\scriptsize"),
            node((X(0) + X(b)) / 2, -15, f"{sums[0]:.3f}", "text=ocean"),
            node((X(b) + X(2 * b)) / 2, -15, f"{sums[1]:.3f}", "text=ocean"),
            node((X(2 * b) + X(560)) / 2, -15, f"{sums[2]:.3f}", "text=ember"),
        )
    )
    return wrap(
        g,
        r"""Coefficients of $xF(x)^4$ for $\omega=128$
and $b=182$. The available serial degrees are shaded blue.
The vertical strokes show signed coefficients, omitting
order one (about $0.3327$) and orders above $560$ for clarity.
The row below the axis sums absolute values in each of the
three bands, including the omitted coefficients.""",
        "spectrum",
    )


def states():
    g = [
        node(0, 144, r"\bfseries Two distributions on spectra", "anchor=west"),
        node(2, 102, "First", "anchor=west"),
        node(2, 58, "Second", "anchor=west"),
    ]
    for x, y in [(58, 102), (58, 58)]:
        p = 0.32 if y == 102 else 0.30
        q = 0.27 if y == 102 else 0.26
        start = x
        for v, name, c in [
            (p, r"$X_1$", "ocean!25"),
            (q, r"$X_2$", "ocean!14"),
            (0.14, r"$Y$", "stone!12"),
            (1 - p - q - 0.14, r"$Z$", "ember!18"),
        ]:
            end = start + 337 * v
            g.extend(
                (
                    bar(start, y - 13, end, y + 13, c),
                    node((start + end) / 2, y, name),
                    line(start, y - 13, start, y + 13, "white,line width=1.7pt"),
                )
            )
            start = end
    g.extend(
        (
            line(58, 128, 395, 128, "leader"),
            line(58, 124, 58, 132, "leader"),
            line(395, 124, 395, 132, "leader"),
            node(227, 128, r"Total mass $1$", "fill=white,inner sep=2pt"),
            line(170, 45, 170, 29, "leader"),
            node(170, 20, r"Phase tests", "text=ocean"),
            line(270, 45, 270, 29, "leader"),
            node(270, 20, "Smooth draw"),
            line(346, 45, 346, 29, "leader"),
            node(352, 20, "Remainder", "text=ember"),
        )
    )
    return wrap(
        g,
        r"""Two example draws with two active eigenvalues.
The first two distributions change between the experiments.
The law of $Y$ is fixed and smooth. The last eigenvalue $Z$
makes the sum exactly one in each draw. Averaging over $Y$
controls the influence of this dependent entry.""",
        "states",
    )


def ratios():
    with (ROOT / "tones/certified.csv").open() as f:
        rows = list(csv.DictReader(f))

    def X(w):
        return 37 + 58 * log10(w / 64) / log10(2)

    def Y(t):
        return 18 + 40 * (log10(t) + 2)

    def ratio(row, key):
        return float(row[key + "_A_lo"]) ** 2

    g = [
        node(
            3,
            232,
            r"\bfseries Certified lower bounds on the ratio of squared amplitudes",
            "anchor=west",
        )
    ]
    for v, t in (
        (0.01, "0.01"),
        (0.1, "0.1"),
        (1, "1"),
        (10, "10"),
        (100, "100"),
        (1000, r"1\,000"),
    ):
        y = Y(v)
        g.extend(
            (
                line(37, y, 385, y, "ink" if v == 1 else "guide"),
                node(34, y, "$" + t + "$", "anchor=east"),
            )
        )
    for k in range(7):
        x = X(64 * 2**k)
        g.extend((line(x, 18, x, 218), node(x, 8, str(64 * 2**k))))
    for k, style, fn in (("standard", "hot", square), ("relaxed", "other", dot)):
        pts = [(X(int(t["frequency"])), Y(ratio(t, k))) for t in rows]
        g.append(curve(pts, style))
        for x, y in pts:
            g.append(fn(x, y))
    g.extend(
        (
            node(135, 185, r"$s=b$", "text=ember,fill=white,inner sep=1pt"),
            line(149, 183, X(512), Y(ratio(rows[6], "standard")), "ember"),
            node(274, 119, r"$s=2b$", "text=ocean,fill=white,inner sep=1pt"),
            line(287, 121, X(2048), Y(ratio(rows[9], "relaxed")), "ocean"),
            node(358, 90, "Equal to direct", "fill=white,inner sep=1.5pt"),
            node(214, -6, r"Frequency $\omega$"),
        )
    )
    return wrap(
        g,
        r"""Lower bounds for the mixture divided by the direct
squared amplitude, which is one. Both axes are logarithmic.
Markers show the eleven tested frequencies. Lines guide
the eye. Values below one leave the comparison undecided.
The two series use separate linear functionals.""",
        "ratio",
    )


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("paper", choices=("mesh", "waves"))
    p.add_argument("--check", type=Path)
    a = p.parse_args()
    plots = (
        (mesh, disk, movement, comb)
        if a.paper == "mesh"
        else (limits, spectrum, states, ratios)
    )
    if a.check:
        s = a.check.read_text()
        for plot in plots:
            require(s.count(plot()) == 1, "figure mismatch: " + plot.__name__)
        print(len(plots), "vector figures match", a.paper)
    else:
        print("\n\n".join(plot() for plot in plots))


if __name__ == "__main__":
    main()
