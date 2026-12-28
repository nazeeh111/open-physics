"""Regenerate the two TikZ figures from the four-root check and cycle.

Display coordinates describe the curves. All peak labels use rational
enclosures. Pass --check path/to/powers.tex to compare the embedded figures.
"""

from argparse import ArgumentParser
from math import prod
from pathlib import Path

from check import interval, need, peaks, roots


def point(x, y):
    return f"({x:.3f},{y:.3f})"


def line(seq):
    return "\n".join(" ".join(seq[j : j + 5]) for j in range(0, len(seq), 5))


def labels(l, u, digits):
    n = 10**digits
    a, b = (2 * l * n + 1) // 2, (2 * u * n + 1) // 2
    need(a == b, "rounding")
    return f"{a // n}.{a % n:0{digits}d}"


def example():
    a, b, c, cost = roots()
    x, _, lo, hi = max(peaks(3), key=lambda row: row[2])
    at_peak = labels(lo, hi, 3)

    def xx(v):
        return 226 + 182 * v

    def yy(v):
        return 12 + 5.8 * v

    def val(v):
        return 512 * prod(
            abs(v - z) ** e
            for z, e in zip(
                (float(a[0]), float(b[0]), -float(b[0]), -float(a[0])), (4, 0, 6, 2)
            )
        )

    out = [
        r"""\begin{figure}[t]
\centering
\begin{tikzpicture}[x=1pt,y=1pt,font=\sffamily\footnotesize,
    text=ink,line cap=round,line join=round]
\node[anchor=west] at (0,136) {\bfseries A\quad A peak between samples};
\node[anchor=east] at (414,136) {$p=3$ \quad Squared magnitude of the first factor};"""
    ]
    for v in (0, 5, 10, 15):
        out.append(rf"\draw[guide] {point(44, yy(v))} -- {point(408, yy(v))};")
        out.append(rf"\node[left=4pt] at {point(44, yy(v))} {{${v}$}};")
    for v, t in ((-1, "-1"), (-0.5, "-0.5"), (0, "0"), (0.5, "0.5"), (1, "1")):
        out.append(rf"\node[below=2pt] at {point(xx(v), 12)} {{${t}$}};")
    out.append(r"\node[right] at (416,12) {$x$};")
    samples = [-1, -float(c[0]), 0, float(c[0]), 1]
    z = yy(float(cost[0]))
    out.append(rf"\draw[other] (44,{z:.3f}) -- (408,{z:.3f});")
    out.append(
        rf"\node[anchor=south west,text=ocean] at (45,{z + 1:.3f}) {{Balanced cost \enspace ${labels(*cost, 3)}$}};"
    )
    path = [point(xx(v), yy(val(v))) for v in (j / 240 for j in range(-240, 241))]
    out.extend((r"\draw[hot] plot coordinates {", line(path), "};"))
    for v in samples:
        out.append(
            rf"\draw[fill=white,draw=ink,line width=.9pt] {point(xx(v), yy(val(v)))} circle (2.4pt);"
        )
    top = point(xx(float(x)), yy(float(lo)))
    out.append(rf"\fill[ember] {top} circle (2.6pt);")
    out.append(
        rf"\draw[leader] {top} -- ++(-17,4) -- ++(-9,0) node[left,text=ember] {{Peak \enspace $\mathbf{{{at_peak}}}$}};"
    )
    v = samples[-2]
    out.append(
        rf"\draw[leader] {point(xx(v) + 2, yy(val(v)) + 3)} -- (371,73) -- (399,73);"
    )
    out.append(
        r"\node[anchor=south,align=center] at (383,74) {Highest sample\\$\mathbf{5.038}$};"
    )
    out.append(r"""\node[anchor=west] at (0,-33) {\bfseries B\quad The winning split changes};
\node[anchor=east] at (414,-33) {Cost over the full interval};""")

    def px(p):
        return 44 + 26 * (p - 11)

    def py(v):
        return -158 + 117 * (v - 5.45)

    for v in (5.5, 5.75, 6, 6.25):
        out.append(rf"\draw[guide] {point(44, py(v))} -- {point(408, py(v))};")
        out.append(rf"\node[left=3pt] at {point(44, py(v))} {{${v:.2f}$}};")
    path = []
    z = py(float(cost[0]))
    out.append(rf"\draw[other] (44,{z:.3f}) -- (408,{z:.3f});")
    out.append(
        rf"\node[anchor=south east,text=ocean] at (411,{z + 1:.3f}) {{Balanced}};"
    )
    for p in range(11, 26, 2):
        lo, hi = interval(p)
        path.append(point(px(p), py(float(lo))))
        out.append(rf"\node[below=2pt] at {point(px(p), -158)} {{${p}$}};")
        if p in (15, 17):
            off = 12 if p == 15 else -21
            align = "west" if p == 15 else "east"
            direction = 1 if p == 15 else -1
            dest = point(px(p) + direction * 12, py(float(lo)) + off)
            out.append(
                rf"\draw[leader] {path[-1]} -- {dest} node[anchor={align}] {{${labels(lo, hi, 3)}$}};"
            )
    out.append(r"\node[right] at (416,-158) {$p$};")
    out.append(r"\draw[leader] (95,-93) -- (82,-101) node[left=2pt,text=ember] {Triangular};")
    out.extend((r"\draw[hot] plot coordinates {", line(path), "};"))
    for pt in path:
        out.append(rf"\fill[ember] {pt} circle (2.5pt);")
    out.append(r"""\end{tikzpicture}
\caption{The four-root example. In A, open circles mark the five
extrema of $T_4$. The triangular split has reflected factors, so
its cost is the highest point of the solid curve. In B, dots are
costs for odd powers. The straight segments guide the eye. The
dashed line is the balanced cost $3+2\sqrt2$ in both panels.}
\label{fig:four}
\end{figure}""")
    return "\n".join(out)


def heights():
    s = [1, -3, 5, -7, 7, -5, 3, -1]
    w = s + s[::-1]
    h = [0]
    inc = 0.5
    for i in range(16):
        if i:
            inc += (w[i - 1] + w[i]) / 2
        h.append(h[-1] + inc)
    need(h[-1] == 0 and set(h) == {-0.5, 0, 0.5}, "heights")
    out = [
        r"""\begin{figure}[t]
\centering
\begin{tikzpicture}[x=1pt,y=1pt, font=\sffamily\footnotesize,
    text=ink,line cap=round,line join=round]
\node[anchor=west] at (0,171) {\bfseries A\quad Eight multiplicity differences};
\node[anchor=east] at (420,171) {Sign removed \enspace $(-1)^is_i$};
\draw[guide] (42,100) -- (407,100);
\node[anchor=east] at (33,91) {$s_i$};"""
    ]

    def xx(j):
        return 64 + 46 * j

    pp = [point(xx(i), 100 + 6 * abs(u)) for i, u in enumerate(s)]
    out.append(r"\draw[hot] " + " -- ".join(pp) + ";")
    for i, u in enumerate(s):
        out.append(rf"\draw[leader] ({xx(i)},100) -- {pp[i]};")
        out.append(rf"\fill[ember] {pp[i]} circle (2.6pt);")
        out.append(rf"\node at ({xx(i)},91) {{${u:+d}$}};")
    out.append(r"""\node[anchor=west] at (0,66) {\bfseries B\quad The resulting heights on one cycle};
\node[anchor=east] at (420,66) {Site $16$ repeats site $0$};
\node[anchor=east] at (35,42) {$\frac12$};
\node[anchor=east] at (35,23) {$0$};
\node[anchor=east] at (35,4) {$-\frac12$};
\draw[guide] (42,23) -- (408,23);""")

    def hx(i):
        return 42 + 22.875 * i

    ps = [point(hx(i), 23 + 38 * u) for i, u in enumerate(h)]
    out.append(r"\draw[draw=ocean,line width=1.1pt] " + " -- ".join(ps) + ";")
    for i, v in enumerate(ps):
        if i % 2:
            out.append(rf"\fill[ocean] {v} circle (2.6pt);")
        else:
            out.append(
                rf"\draw[draw=ink,fill=white,line width=.8pt] {v} circle (2.3pt);"
            )
            out.append(rf"\node at ({hx(i)},-9) {{${i}$}};")
    out.append(r"""\node[anchor=east] at (34,-9) {$j$};
\end{tikzpicture}
\caption{The triangular split for $m=8$. Reflect the eight
entries in A before computing the heights in B. The open sites
have height zero. The filled sites form two runs around the
cycle. The closest high and low sites at $j=3,5$ witness
the full sampled oscillation.}
\label{fig:cycle}
\end{figure}""")
    return "\n".join(out)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    for figure in (example(), heights()):
        if args.check:
            need(figure in args.check.read_text(), "changed figure")
        else:
            print(figure)
