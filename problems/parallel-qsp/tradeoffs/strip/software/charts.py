"""Regenerate the vector illustrations for the strip theorem. Python 3.12."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
TEX = HERE.parent if HERE.name == "anc" else HERE
STYLE = r"""\begin{figure}[tbp]
\centering
\begin{tikzpicture}[font=\footnotesize,x=1cm,y=1cm,every node/.style={inner sep=1.6pt}]
\definecolor{ink}{RGB}{23,45,64}
\definecolor{teal}{RGB}{0,96,98}
\definecolor{redink}{RGB}{162,59,29}
\tikzset{gridline/.style={draw=black!16,line width=.4pt},
   axis/.style={draw=black!62,line width=.45pt},
   primary/.style={draw=teal,line width=1.15pt,line join=round},
   second/.style={draw=redink,dash pattern=on 3pt off 1.9pt,line width=1pt,line join=round}}
"""
END = r"\end{tikzpicture}" + "\n"


def label(x, y, text, style="ink"):
    return rf"\node[{style}] at ({x:.4f},{y:.4f}) " + "{" + text + "};\n"


def segment(points, style):
    coords = [f"({float(x):.5f},{float(y):.5f})" for x, y in points]
    data = "\n".join(" ".join(coords[j : j + 4]) for j in range(0, len(coords), 4))
    return rf"\draw[{style}] plot coordinates " + "{\n" + data + "\n};\n"


def geometry():
    s = STYLE
    w = 6.1
    height = 2.98
    x0 = 0.55
    s += label(3.55, 4.53, "Which point is largest?", r"font=\small\bfseries,ink")
    s += label(11.16, 4.53, "How many roots can escape?", r"font=\small\bfseries,ink")
    for j, (v, t) in enumerate([(0, "0"), (0.5, "1/2"), (1, "1")]):
        s += segment([(x0, v * height), (x0 + w, v * height)], "gridline" if j else "axis")
        s += label(x0 - 0.07, v * height, f"\u0024{t}\u0024", "left,ink")
    s += segment([(x0, 0), (x0, height)], "axis")
    for j in range(5):
        s += segment([(x0 + j * w / 4, 0), (x0 + j * w / 4, -0.08)], "axis")
    for j in (-1, 0, 1):
        s += label(x0 + (1 + j) * w / 2, -0.3, "$" + str(j) + "$")
    s += label(3.6, -0.83, r"Input $x$")
    for j, (z, t) in enumerate([(Q(1, 3), r"$a^2=1/3$"), (Q(2, 3), r"$a^2=2/3$")]):
        rule = "primary" if j == 0 else "second"
        s += segment([(x0 + 0.03 + 3.2 * j, 3.73), (x0 + 0.64 + 3.2 * j, 3.73)], rule)
        s += label(x0 + 0.72 + 3.2 * j, 3.73, t, "right,ink")
        points = []
        for i in range(241):
            x = Q(i - 120, 120)
            points.append((x0 + w * i / 240, height * abs(x * x - z) / max(z, 1 - z)))
        for x in (-(float(z) ** 0.5), float(z) ** 0.5):
            points.append((x0 + w * (x + 1) / 2, 0))
        s += segment(sorted(points), rule)
    x1 = 8.13
    for v in (0, 1, 2):
        s += segment(
            [(x1, v * height / 2), (x1 + w, v * height / 2)], "gridline" if v else "axis"
        )
        s += label(x1 - 0.08, v * height / 2, "$" + str(v) + "$", "left,ink")
    s += label(11.25, 3.73, r"Power of $q$ at $k=8$")
    s += label(11.18, -0.83, r"Allowed exceptions $m$")
    for j in range(9):
        a = min(4, j)
        power = Q(a * (8 - a), 8)
        y = float(power) * height / 2
        x = x1 + j * w / 8
        rule = "primary" if j < 4 else "draw=ink,line width=1.15pt"
        color = "teal" if j < 4 else "ink"
        s += segment([(x, 0), (x, y)], rule)
        s += rf"\fill[{color}] ({x:.4f},{y:.4f}) circle (2pt);" + "\n"
        s += label(x, -0.3, "$" + str(j) + "$")
    s += segment([(x1 + w / 2, height), (x1 + w, height)], "draw=ink,thin,dotted")
    return (
        s
        + END
        + r"""\caption{Left, the magnitude of $x^2-a^2$ divided by its maximum.
The center overtakes the endpoints as $a^2$ passes $1/2$.
Right, the sharp worst-case power when all but $m$ roots lie
in the critical strip. At eight slots it levels off at four exceptions.}
\label{fig:overview}
\end{figure}
"""
    )


def assignments():
    s = STYLE
    for j, (title, rows) in enumerate(
        [
            ("Grouped by location", [[0, 0], [1, 1], [1, 1], [1, 1]]),
            ("Spread across slots", [[0, 1], [0, 1], [1, 1], [1, 1]]),
        ]
    ):
        dx = 7.5 * j
        s += label(dx + 3.65, 3.85, title, r"font=\small\bfseries,ink")
        s += label(dx + 0.52, 3.13, "Slot")
        s += label(dx + 2.09, 3.13, "Roots")
        s += label(dx + 4.49, 3.13, r"Weight sum")
        for i, row in enumerate(rows):
            y = 2.58 - 0.55 * i
            s += label(dx + 0.52, y, str(i + 1))
            for b, num in enumerate(row):
                x = dx + 1.75 + 0.59 * b
                if num == 0:
                    s += (
                        rf"\fill[redink] ({x - 0.102:.4f},{y - 0.102:.4f}) rectangle ++(.204,.204);"
                        + "\n"
                    )
                else:
                    s += rf"\fill[teal] ({x:.4f},{y:.4f}) circle (2.8pt);" + "\n"
            score = sum([3, -1][num] for num in row)
            x = dx + 4.02 + 0.327 * score
            color = "redink" if score > 0 else "teal"
            s += segment([(dx + 4.02, y), (x, y)], "draw=" + color + ",line width=2pt")
            s += label(
                x + (0.1 if score > 0 else -0.1),
                y,
                "$" + str(score) + "$",
                ("right" if score > 0 else "left") + ",ink",
            )
        s += segment([(dx + 4.02, 0.69), (dx + 4.02, 2.83)], "axis")
        s += label(dx + 3.64, 0.038, r"$K=(3/2)^6$" if not j else r"$K=(3/2)^4$")
    return (
        s
        + END
        + r"""\caption{A square marks the root $-19/35$ and a dot the root $1/5$.
Each bar gives the signed sum of its two weights. Only positive
sums enter the exponent of the cost because the overall sum is zero.}
\label{fig:weights}
\end{figure}
"""
    )


def check():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    out = parser.parse_args().output
    if out:
        out.mkdir(exist_ok=False)
    for name, data in [("geometry", geometry()), ("weights", assignments())]:
        file = name + ".tex"
        if out:
            (out / file).write_text(data)
        elif (TEX / file).read_bytes() != data.encode():
            raise ValueError("plot mismatch " + name)
        print("Figure", name, len(data))


if __name__ == "__main__":
    check()
