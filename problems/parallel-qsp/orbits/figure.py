"""Draw certified ranges for the Chebyshev marker fraction in spread.tex."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "software"))
from marker_orbit_check import check, read


def records(directory=HERE):
    rows = sorted((check(read(f), f.stem == "chebyshev") for f in directory.glob("*.json")),
                  key=lambda a: a["lower"])
    if len(rows) != 11 or rows[3]["density"] != Q(372, 439):
        raise ValueError("unexpected proof set")
    for a, b in zip(rows, rows[1:]):
        if a["upper"] >= b["lower"] or a["density"] <= b["density"]:
            raise ValueError("overlapping parameter ranges or reversed order")
    return rows


def figure():
    rows = records()
    out = [r"""\begin{figure}[tb]
\centering
\begin{tikzpicture}[x=1pt,y=1pt,font=\sffamily\footnotesize,
    line cap=round,line join=round,text=ink]"""]

    def panel(A, B, y0, y1, bottom, h, ticks, levels, heading):
        left, right = 56, 405
        x = lambda v: left + (right-left)*(float(v)-A)/(B-A)
        y = lambda v: bottom + h*(float(v)-y0)/(y1-y0)
        out.append(rf"\node[anchor=west] at (0,{bottom+h+18}) {{\bfseries {heading}}};")
        for d, tag in levels:
            out.append(rf"\draw[guide] ({left},{y(d):.2f}) -- ({right},{y(d):.2f});")
            out.append(rf"\node[anchor=east] at ({left-3},{y(d):.2f}) {{{tag}}};")
        for t in ticks:
            u = x(t)
            out.append(rf"\draw[guide] ({u:.2f},{bottom-2}) -- ({u:.2f},{bottom+h});")
            out.append(rf"\node[below] at ({u:.2f},{bottom-1}) {{\({t}\)}};")
        out.append(rf"\node[anchor=east] at (45,{bottom-9}) {{$A$}};")
        out.append(rf"\begin{{scope}}\clip ({left},{bottom}) rectangle ({right},{bottom+h+1});")
        for a, b in zip(rows, rows[1:]):
            u, v = a["upper"], b["lower"]
            if float(u) < B and float(v) > A:
                out.append(rf"\fill[ocean!13] ({x(u):.2f},{y(a['density']):.2f}) rectangle"
                           rf" ({x(v):.2f},{y(b['density']):.2f});")
        for a in rows:
            u, v, d = a["lower"], a["upper"], a["density"]
            if float(u) < B and float(v) > A and d != Q(372,439):
                out.append(rf"\draw[ocean,line width=2.5pt] ({x(u):.2f},{y(d):.2f}) --"
                           rf" ({x(v):.2f},{y(d):.2f});")
        out.append(r"\end{scope}")
        u, v = x((rows[3]["lower"]+rows[3]["upper"])/2), y(Q(372,439))
        out.append(rf"\fill[ember] ({u:.2f},{v:.2f}) circle (2.8);")
        if A < 2.5:
            out.append(rf"\draw[stone,dashed] ({x(2.54):.2f},{y(.819):.2f})"
                       rf" rectangle ({x(2.86):.2f},{y(.889):.2f});")
        else:
            out.append(rf"\draw[leader] ({u+3:.2f},{v+3:.2f}) -- ({u+20:.2f},{v+23:.2f}) -- ++(15,0);")
            out.append(rf"\node[anchor=west,text=ember] at ({u+35:.2f},{v+23:.2f}) {{$A=\mathrm{{e}}$}};")
    panel(2, 4.8, .64, 1.01, 203, 111, [2,2.4,2.8,3.2,3.6,4,4.4,4.8],
          [(1,"$1$"), (4/5,"$4/5$"), (3/4,"$3/4$"), (2/3,"$2/3$")],
          r"A\quad Limiting markers per root location")
    panel(2.54, 2.86, .819, .889, 44, 110, [2.54,2.62,"2.70",2.78,2.86],
          [(7/8,"$7/8$"), (6/7,"$6/7$"), (372/439,"$372/439$"), (5/6,"$5/6$")],
          r"B\quad Near the ordinary squared Chebyshev filter")
    out.append(r"""\draw[ocean,line width=2.5pt] (24,7) -- (44,7);
\node[anchor=west] at (47,7) {Certified value};
\fill[ocean!13] (151,2) rectangle (169,12);
\node[anchor=west] at (172,7) {Possible range};
\fill[ember] (298,7) circle (2.8);
\node[anchor=west] at (304,7) {Squared filter};
\end{tikzpicture}
\caption{Bounds on $d(A)$ from two chains of intervals per
parameter range. Each solid segment shows a constant value.
In the spaces between them, monotonicity confines the graph
to the shaded rectangles. Panel B enlarges the dashed box in A.
The interval certified around $\mathrm e$ is too narrow to
draw at this scale and is shown by a dot.}
\label{fig:orbit}
\end{figure}""")
    return "\n".join(out)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    s = figure()
    if args.check:
        if s not in args.check.read_text():
            raise ValueError("marker-density figure drift")
    else:
        print(s)
