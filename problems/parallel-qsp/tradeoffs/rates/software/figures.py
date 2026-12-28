"""Regenerate the article's vector illustrations from the formulas and checked examples.

Run without options to check the saved plot coordinates. Lines join the
displayed samples. Analytic bounds and certificates are separate from the plots.
"""

import json
from argparse import ArgumentParser
from math import acos, asin, pi, sin, sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
TEX = HERE.parent if HERE.name == "anc" else HERE
style = r"""
\centering
\begin{tikzpicture}[x=1cm,y=1cm,font=\footnotesize, every node/.style={inner sep=1.7pt}]
\definecolor{qink}{RGB}{25,46,68}
\definecolor{qteal}{RGB}{0,98,99}
\definecolor{qred}{RGB}{164,60,28}
\definecolor{qgray}{RGB}{102,112,121}
\tikzset{qaxis/.style={draw=qgray,line width=.5pt},
 qguide/.style={draw=black!18,line width=.38pt},
 qfirst/.style={draw=qteal,line width=1.15pt,line join=round},
 qsecond/.style={draw=qred,line width=1.05pt,dash pattern=on 3pt off 1.7pt,line join=round}}
"""
end = r"\end{tikzpicture}" + "\n"


def node(x, y, label, options=""):
    return r"\node[" + options + f"] at ({x:.5f},{y:.5f}) " + r"{" + label + "};\n"


def line(points, options="qfirst"):
    values = [f"({x:.6f},{y:.6f})" for x, y in points]
    lines = [" ".join(values[j : j + 4]) for j in range(0, len(values), 4)]
    return r"\draw[" + options + "] plot coordinates {\n" + "\n".join(lines) + "\n};\n"


def axes(dx, w, H, xx, yy):
    s = ""
    for y, label in yy:
        s += line([(dx, y * H), (dx + w, y * H)], "qguide")
        s += node(dx - 0.065, y * H, label, "left,qink")
    s += line([(dx, H), (dx, 0), (dx + w, 0)], "qaxis")
    for x, label in xx:
        s += line([(dx + x * w, 0), (dx + x * w, -0.095)], "qaxis")
        s += node(dx + x * w, -0.13, label, "below,qink")
    return s


def read(name):
    return json.loads((HERE / "cases" / name).read_text())


def write(data):
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="optional new directory for TeX files")
    out = parser.parse_args().output
    if out:
        out.mkdir(exist_ok=False)
    for name, value in data.items():
        src = TEX / (name + ".tex")
        if out:
            (out / src.name).write_text(value)
        elif src.read_bytes() != value.encode():
            raise ValueError(f"figure changed: {name}")
        print(name, len(value), "bytes")


def assignments():
    a = read("opposite.proof.json")
    if a["input"] != {"k": 4, "q": 12, "sites": [[0, 0, 44], [-1, 0, 2], [1, 0, 2]]}:
        raise ValueError("figure input")
    s = style
    w, H = 6.25, 2.08
    for side, mode in enumerate(["continue", "restart"]):
        dx = 0.54 + side * 7.62
        data = a["allocations"][mode]
        title = ["Continue the cycle", "Restart at slot one"][side]
        s += node(dx + w / 2, 4.84, title, "qink,font=\\small\\bfseries")
        for j, (blank, minus, plus) in enumerate(data["rows"]):
            kinds = [0] * blank + [-1] * minus + [1] * plus
            if len(kinds) != 12:
                raise ValueError("row")
            y = 4.315 - 0.335 * j
            s += node(dx + 0.045, y, "$" + str(j + 1) + "$", "qteal" if j < 2 else "qred")
            for t, m in enumerate(kinds):
                x = dx + 0.48 + t * 0.505
                if m == 0:
                    s += rf"\fill[qgray!62] ({x:.4f},{y:.4f}) circle (1.6pt);" + "\n"
                elif m == -1:
                    s += (
                        rf"\fill[qink] ({x - 0.083:.4f},{y - 0.083:.4f}) rectangle ++(.166,.166);"
                        + "\n"
                    )
                else:
                    s += (
                        rf"\draw[qink,line width=.8pt] ({x:.4f},{y:.4f}) circle (2.55pt);"
                        + "\n"
                    )
        s += axes(dx, w, H, [(0, "$-1$"), (0.5, "$0$"), (1, "$1$")], [(0, "$0$"), (1, "$1$")])
        for j in [2, 0]:
            a0, b, c = data["rows"][j]
            norm = 2 if a0 == 11 else 5**5 / 6**6 if a0 == 10 else 1
            X = sorted(set([-1 + i / 120 for i in range(241)] + [-sqrt(5 / 6), sqrt(5 / 6)]))
            pts = [
                (dx + (1 + x) * w / 2, H * abs(x) ** a0 * (1 + x) ** b * (1 - x) ** c / norm)
                for x in X
            ]
            s += line(pts, "qsecond" if j else "qfirst")
        s += node(
            dx + w / 2,
            -0.83,
            [r"$K_{\rm alloc}^2\approx 244\,152\,755$", r"$K_{\rm alloc}^2\approx 19.20$"][
                side
            ],
            "qink",
        )
    s += r"""
\draw[qfirst] (2.61,2.70)--(3.20,2.70);
\node[right] at (3.27,2.70) {Slots $1,2$};
\draw[qsecond] (8.96,2.70)--(9.55,2.70);
\node[right] at (9.62,2.70) {Slots $3,4$};
"""
    return (
        r"\begin{figure}[tbp]"
        + "\n"
        + s
        + end
        + r"""\caption{The same 48 roots in two allocations. Each row is a
degree-12 factor. A dot represents $0$, a square $-1$ and an open
circle $1$. The curves show the magnitude in each pair of slots
divided by its own maximum. On the left those maxima are at
opposite ends. On the right two slots have both exceptional roots.}
\label{fig:slots}
\end{figure}
"""
    )


def prices():
    s = style
    w, H = 6.04, 2.75
    dx = 0.64
    price = [
        (-1, 1),
        (-2 / 3, 2 / 3),
        (-3 / 5, 4 / 5),
        (-1 / 3, 2 / 3),
        (1 / 3, 4 / 3),
        (2 / 3, 2 / 3),
        (1, 1),
    ]
    s += node(dx + w / 2, 3.36, r"Price per root $d(y)$", "qink,font=\\small")
    s += axes(
        dx,
        w,
        H,
        [(0, "$-1$"), (0.5, "$0$"), (2 / 3, "$1/3$"), (1, "$1$")],
        [(0, "$0$"), (0.5, "$2/3$"), (1, "$4/3$")],
    )
    pts = [(dx + (y + 1) * w / 2, 3 * H * d / 4) for y, d in price]
    s += line(pts)
    for x, y in pts:
        s += rf"\fill[qteal] ({x:.5f},{y:.5f}) circle (1.65pt);" + "\n"
    s += node(dx + w / 2, -0.82, r"Root position $y$", "qink")
    dx += 7.74
    m, lam, theta = 6 / 25, 191 / 200, acos(1 / 3)

    def hole(x):
        c = abs(sin(x / 2))
        return 1 if c <= m else 1 - sqrt(1 - (m / c) ** 2)

    def density(t):
        return 1 - lam * (hole(t - theta) + hole(t + theta))

    s += node(dx + w / 2, 3.36, r"Continuous density $R(t)$", "qink,font=\\small")
    s += axes(
        dx,
        w,
        H,
        [(0, "$0$"), (theta / pi, r"$\theta_0$"), (1, r"$\pi$")],
        [(0, "$0$"), (0.5, "$1/2$"), (1, "$1$")],
    )
    edge0, edge1 = theta - 2 * asin(m), theta + 2 * asin(m)
    grid = [edge0 * (1 - (j / 90) ** 2) for j in range(90, -1, -1)]
    grid += [edge0 + (edge1 - edge0) * j / 80 for j in range(1, 81)]
    grid += [edge1 + (pi - edge1) * (j / 90) ** 2 for j in range(1, 91)]
    pts = [
        (
            dx + w * t / pi,
            H * density(t)
            if t not in (edge0, edge1)
            else H * (1 - lam * (1 + hole(t + theta))),
        )
        for t in grid
    ]
    s += line(pts)
    center = dx + w * theta / pi
    s += line([(center, 0.11), (center, 1.39)], "qsecond")
    s += node(
        center,
        1.70,
        r"\shortstack{Atom at $\theta_0$\\mass $0.4584$}",
        "qred,fill=white,align=center",
    )
    s += node(dx + w / 2, -0.82, r"Angle $t$ with $y=\cos t$", "qink")
    return (
        r"\begin{figure}[tbp]"
        + "\n"
        + s
        + end
        + r"""\caption{The construction at local degree two. The largest
price in our table occurs at $y=1/3$. The law puts a mass
$2\lambda m$ there, at angle $\theta_0$, and reduces the continuous
density on either side. The dashed line locates the atom. Its
height has no numerical meaning.}
\label{fig:law}
\end{figure}
"""
    )


if __name__ == "__main__":
    write({"allocations": assignments(), "prices": prices()})
