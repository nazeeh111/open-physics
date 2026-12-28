"""Recreate the first spread figure from the three-marker certificate."""

import sys
from argparse import ArgumentParser
from math import factorial, prod
from pathlib import Path

base = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(base / "software"))
from cases import transform
from markers_check import check, instance
from verify import read, require


def illustration():
    row = "cos-16-2-4"
    doc = read(base / "markers" / f"{row}.json")
    core = read(base / "joins" / f"{row}.json")["core"]
    result = check(core, doc, expected=transform("cos", 16, 2, 4), optimal=True)
    require(result == {"lower": 3, "upper": 3, "boxes": 39}, "example")
    B, roots, lo, hi = instance(core)
    pts = [(a / B, b / B) for a, b in roots]
    target = (lo + hi) / (2 * B**32)
    markers = [v / B for v in doc["points"]]
    witness = [(x / B, v / B) for x, v in doc["witness"]]

    def rad(x):
        d = [(x - a) ** 2 + b * b for a, b in pts]
        l, r = 0.0, 1.0
        for _ in range(50):
            t = (l + r) / 2
            if prod(u + t for u in d) <= target:
                l = t
            else:
                r = t
        return (l + min(d)) ** 0.5

    def xx(x):
        return 221 + 178 * x

    def path(seq):
        seq = [f"({xx(t):.3f},{y:.3f})" for t, y in seq]
        return "\n".join(" ".join(seq[i : i + 5]) for i in range(0, len(seq), 5))

    out = [
        r"""\begin{figure}[t]
\centering
\begin{tikzpicture}[x=1pt,y=1pt,font=\sffamily\footnotesize,
   line join=round,line cap=round,text=ink]
\node[anchor=west] at (0,218) {\bfseries A\quad The response and three markers};
\node[anchor=east] at (416,218) {Degree 32};
\draw[guide] (43,197) -- (399,197);
\draw[guide] (43,141) -- (399,141);
\node[left] at (38,197) {$1$};
\node[left] at (38,141) {$0$};"""
    ]
    for m in markers:
        out.append(rf"\draw[other] ({xx(m):.2f},136) -- ({xx(m):.2f},202);")
        out.append(
            rf"\fill[ocean] ({xx(m):.2f},134) ++(-2.6,-2.6) rectangle ++(5.2,5.2);"
        )
    ts = [j / 150 for j in range(-150, 151)]

    def height(x):
        return (
            sum((-1) ** j * (4 * x) ** (2 * j) / factorial(2 * j) for j in range(9))
            ** 2
        )

    out += [
        r"\draw[hot] plot coordinates {",
        path([(x, 141 + 56 * height(x)) for x in ts]),
        "};",
    ]
    out.append(
        r"\node[anchor=west] at (0,111) {\bfseries B\quad Three disjoint witness intervals};"
    )
    out.append(r"\node[anchor=east] at (416,111) {Clipped to $[-1,1]$};")
    for t in [-1, -0.5, 0, 0.5, 1]:
        out.append(rf"\node at ({xx(t):.2f},-3) {{${t}$}};")
    out.append(r"\draw[draw=stone] (43,9) -- (399,9);")
    out.append(r"\node[right=2pt] at (401,9) {$x$};")
    for m in markers:
        out.append(rf"\draw[other] ({xx(m):.2f},9) -- ({xx(m):.2f},92);")
        out.append(
            rf"\fill[ocean] ({xx(m):.2f},9) ++(-2.6,-2.6) rectangle ++(5.2,5.2);"
        )
    for j, (x, r) in enumerate(witness):
        v = 79 - 23 * j
        x1, x2 = xx(max(-1, x - r)), xx(min(1, x + r))
        out.append(
            rf"\draw[draw=ink,line width=1.4pt] ({x1:.3f},{v}) -- ({x2:.3f},{v});"
        )
        for t in [x1, x2]:
            out.append(
                rf"\draw[draw=ink,line width=1pt] ({t:.3f},{v - 3}) -- ({t:.3f},{v + 3});"
            )
        out.append(rf"\fill[ember] ({xx(x):.3f},{v}) circle(2.4pt);")
        require(rad(x) < r + 0.00001, "witness radius")
    out.append(r"""\node[anchor=west] at (141,79) {Test at $-1$};
\node[anchor=east] at (95,56) {Near zero};
\node[anchor=east] at (298,33) {Near $1$};
\end{tikzpicture}
\caption{Why three markers suffice and two cannot. The curve
in A is the square of the degree-16 cosine approximation in
\eqref{cosine7}. Dashed lines show the three marker locations.
Each horizontal segment in B encloses one required interval.
Their disjointness forces three markers. Dots are the test
positions. The covering proof checks all real inputs in
$[-1,1]$ by subdivision.}
\label{fig:markers}
\end{figure}""")
    return "\n".join(out)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    s = illustration()
    if args.check:
        require(s in args.check.read_text(), "marker figure drift")
    else:
        print(s)
