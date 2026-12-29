"""Generate the vector diagrams directly from the two lists and enclosures."""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import pi, sin
from pathlib import Path

from check import A, B, cost, points

ROOT = Path(__file__).resolve().parent
HEAD = r"""\begin{figure}[t]
\centering
\begin{tikzpicture}[x=1pt,y=1pt,font=\sffamily\footnotesize,
    text=ink,line cap=round,line join=round]"""
TAIL = r"\end{tikzpicture}"


def label(x, y, text, opts=""):
    return rf"\node[{opts}] at ({x:.3f},{y:.3f}) {{{text}}};"


def number(x, y, value, opts=""):
    return label(x, y, "$" + str(value) + "$", opts)


def stroke(x1, y1, x2, y2, style="guide"):
    return rf"\draw[{style}] ({x1:.3f},{y1:.3f}) -- ({x2:.3f},{y2:.3f});"


def mark(x, y, palette, size=2.7):
    if palette == "ember":
        return rf"\fill[{palette}] ({x - size:.3f},{y - size:.3f}) rectangle ({x + size:.3f},{y + size:.3f});"
    return rf"\fill[{palette}] ({x:.3f},{y:.3f}) circle ({size:.3f});"


def series(xs, ys, style):
    pts = [f"({x:.3f},{y:.3f})" for x, y in zip(xs, ys)]
    return (
        r"\draw["
        + style
        + "] plot coordinates {\n"
        + "\n".join(" ".join(pts[j : j + 5]) for j in range(0, len(pts), 5))
        + "};"
    )


def switch():
    cert = json.loads((ROOT / "answer.json").read_text())["certificate"]
    c, _ = points(cert)
    g = [
        HEAD,
        label(
            0,
            239,
            r"\bfseries A\quad Copies of each root in the first factor, minus those in the second",
            "anchor=west",
        ),
    ]
    for i, (a, b) in enumerate(zip(A, B)):
        x = 76 + 40 * i
        g.append(number(x, 216, i, "text=stone"))
        for y, w, col in ((191, a, "ocean"), (163, b, "ember")):
            g.append(stroke(x - 13, y, x + 13, y))
            g.append(stroke(x, y, x, y + 4.2 * w, f"draw={col},line width=2.2pt"))
            g.append(mark(x, y + 4.2 * w, col, 2.5))
    g += [
        label(0, 216, "Root index", "anchor=west,text=stone"),
        label(0, 191, r"List $A$", "anchor=west,text=ocean"),
        label(0, 163, r"List $B$", "anchor=west,text=ember"),
        label(
            0,
            130,
            r"\bfseries B\quad Cost of $B$ minus cost of $A$, in millionths",
            "anchor=west",
        ),
    ]

    def X(p):
        return 50 + 41 * (p - 2977) / 2

    def Y(y):
        return 63 + 15 * y

    for y in (-2, 0, 2):
        g.extend(
            [
                number(33, Y(y), y, "anchor=east"),
                stroke(36, Y(y), 385, Y(y), "leader" if y == 0 else "guide"),
            ]
        )
    for p in range(2977, 2994, 2):
        lo = cost(c, p, B, False) - cost(c, p, A, True)
        hi = cost(c, p, B, True) - cost(c, p, A, False)
        if lo * hi <= 0 or hi - lo > Q(1, 10**17):
            raise ValueError("unresolved difference")
        col = "ocean" if lo > 0 else "ember"
        x, y = X(p), Y(float((lo + hi) * 500000))
        g.extend(
            [
                stroke(x, Y(0), x, y, f"draw={col},line width=1.35pt"),
                mark(x, y, col),
                number(x, 3, p, r"font=\sffamily\scriptsize"),
            ]
        )
    g += [
        label(411, 3, r"$p$"),
        label(377, 105, "A wins", "text=ocean,anchor=east"),
        label(38, 28, "B wins", "text=ember,anchor=west"),
        stroke(X(2983), 68, X(2983) - 10, 86, "leader"),
        label(X(2983) - 10, 100, r"$+0.509$", "text=ocean"),
        stroke(X(2985), 58, X(2985) + 12, 38, "leader"),
        label(X(2985) + 12, 25, r"$-0.206$", "text=ember"),
        TAIL,
        r"""\caption{The first change of optimizer for nine roots.
The vertical marks in panel A show signed counts. Each point
in panel B comes from continuous maximization for both lists.
The last circle above zero is at $p=2983$, the first square
below at $2985$. The difference is in units of $10^{-6}$.}
\label{fig:switch}\end{figure}""",
    ]
    return "\n".join(g)


def uneven():
    g = [
        HEAD,
        label(0, 167, r"\bfseries Exact cost for degrees 3 and $15p-3$", "anchor=west"),
    ]

    def X(v):
        return 43 + 337 * v * 2 / pi

    def Y(y):
        return 15 + 25 * y

    for y in range(6):
        g.extend([number(32, Y(y), y, "anchor=east"), stroke(39, Y(y), 385, Y(y))])
    for k, lab in enumerate(("0", r"\pi/8", r"\pi/4", r"3\pi/8", r"\pi/2")):
        g.append(number(X(pi * k / 8), 1, lab))
    g.append(label(411, 1, "$v$"))
    for p, col, style, x0, y0 in (
        (1, "ocean", "other", 80, 149),
        (3, "ember", "hot", 250, 78),
        (9, "ink", "draw=ink,line width=1pt", 310, 48),
    ):
        vs = [(i / 180) * (pi / 2) for i in range(181)]
        y = [sin(v) ** p / sin(v / 5) if v else (5 if p == 1 else 0) for v in vs]
        g.append(series(list(map(X, vs)), list(map(Y, y)), style))
        j = max(range(len(vs)), key=lambda i: y[i])
        g.append(mark(X(vs[j]), Y(y[j]), col, 2.5))
        g.append(number(x0, y0, f"p={p}", f"text={col},fill=white,inner sep=1pt"))
    g.extend(
        [
            TAIL,
            r"""\caption{A small degree forces a large quotient.
With $m=15$ and $l=3$, $T_3$ divides $T_{15}$.
The remaining factor near a zero has magnitude
$\sin^p v/\sin(v/5)$ with $v$ the angular distance
multiplied by $15$. Its maximum is the exact optimum.
The curves illustrate the formula. Markers show the largest
of $181$ samples per curve.}
\label{fig:unequal}\end{figure}""",
        ]
    )
    return "\n".join(g)


def heights(s):
    h = [Q(0)]
    step = (s[0] - Q(1, len(s))) / 2
    for j, w in enumerate(s):
        if j:
            step += Q(w + s[j - 1], 2) - Q(1, len(s))
        h.append(h[-1] + step)
    return h


def height_plot():
    a, b = heights(A), heights(B)
    if [x - y for x, y in zip(a, b)] != [0, *([1] * 8), 0]:
        raise ValueError("interior shift")
    g = [
        HEAD,
        label(
            0,
            156,
            r"\bfseries The same fractional parts, two different heights",
            "anchor=west",
        ),
    ]

    def X(j):
        return 45 + 38 * j

    def Y(t):
        return 58 + 62 * t

    for val in (-0.5, 0, 0.5, 1):
        g.extend(
            [
                stroke(39, Y(val), 393, Y(val), "leader" if not val else "guide"),
                number(32, Y(val), val, "anchor=east"),
            ]
        )
    for i in range(10):
        g.append(number(X(i), 5, i))
    for h, col, sty in ((a, "ocean", "other"), (b, "ember", "hot")):
        xs = list(map(X, range(10)))
        ys = [Y(float(r)) for r in h]
        g.append(series(xs, ys, sty))
        for i, (x, y) in enumerate(zip(xs, ys)):
            g.append(mark(x, y, ("ink" if i in (0, 9) else col)))
    g += [
        label(408, 5, r"$j$"),
        label(325, 129, "List A", "text=ocean"),
        label(305, 17, "List B", "text=ember,fill=white,inner sep=1pt"),
        stroke(X(3), Y(0) + 6, X(3), Y(1) - 6, "<->,draw=stone"),
        label(X(3) - 6, Y(0.5), "one unit", "anchor=east,fill=white,inner sep=1.5pt,text=stone"),
        TAIL,
        r"""\caption{Heights for the two nine-root lists.
All eight interior heights differ by exactly one. This
integer change keeps the fractional parts fixed. In the
second list seven roots have imbalance three in magnitude.
The coincident end heights are marked in black.}
\label{fig:heights}\end{figure}""",
    ]
    return "\n".join(g)


def diagram():
    g = [
        HEAD,
        label(
            0,
            172,
            r"\bfseries Why an odd number of repeats changes the balance",
            "anchor=west",
        ),
    ]
    for row, w in enumerate((0, 1)):
        y = 128 - row * 34
        g.append(number(0, y, f"w={w}", "anchor=west"))
        for j in range(15):
            x = 56 + 24 * j
            active = j % 5 == 2
            if row == 0:
                g.append(number(x, 150, j, r"text=stone,font=\sffamily\scriptsize"))
            if active:
                g.append(
                    rf"\draw[draw=ocean,rounded corners=2pt] ({x - 9},{y - 9}) rectangle ({x + 9},{y + 9});"
                )
            g.append(number(x, y, (2 * j + w) // 5, "text=ocean" if active else ""))
    g += [
        label(0, 150, r"$j$", "anchor=west,text=stone"),
        label(0, 60, "Effect", "anchor=west"),
        stroke(44, 60, 403, 60),
    ]
    for j in [2, 7, 12]:
        x = 56 + 24 * j
        sign = (-1) ** (j + 1)
        g += [
            stroke(x, 60, x, 60 + sign * 14, "hot"),
            mark(x, 60 + sign * 14, "ember"),
            number(x + 15, 60 + sign * 13, f"{sign:+d}", "text=ember"),
        ]
    g += [
        label(
            214,
            8,
            r"Total change in the alternating sum of the heights \quad $-1+1-1=-1$",
        ),
        TAIL,
        r"""\caption{A local rounding rule at slope $2/5$.
The two rows show $\lfloor(2j+w)/5\rfloor$ at consecutive
integer levels. Raising the level changes just the outlined
residue class. Its three occurrences have alternating signs,
giving a net correction of one unit in magnitude.}
\label{fig:round}\end{figure}""",
    ]
    return "\n".join(g)


def all_plots():
    return {
        "SWITCH": switch(),
        "UNEQUAL": uneven(),
        "HEIGHTS": height_plot(),
        "ROUND": diagram(),
    }


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--check", type=Path)
    path = ap.parse_args().check
    for name, code in all_plots().items():
        if path:
            if path.read_text().count(code) != 1:
                raise ValueError(name + " figure differs")
            print(name, "matched")
        else:
            print(code)
