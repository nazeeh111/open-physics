"""Regenerate the two figures using only the saved rational certificates."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import log10
from pathlib import Path

from packet_io import read, require

HERE = Path(__file__).resolve().parent.parent
TEX = HERE if (HERE/"regroup.tex").exists() else HERE.parent


def coordinates():
    cyclic = read(HERE/"cases"/"cyclic.proof.json")
    mirror = read(HERE/"cases"/"mirror.proof.json")
    require(len(cyclic["squared_costs"]) == len(mirror["squared_costs"]) == 16,
            "unexpected plot range")
    result = []
    for i, row in enumerate(cyclic["squared_costs"], 1):
        lo, hi = map(Q, row)
        # Floating point proposes a position. Integer powers verify
        # proximity to every value in the corresponding rational interval.
        t = round(1000*log10((lo+hi)/2))
        require(10**(t-1) < lo**1000 <= hi**1000 < 10**(t+1), "plot error")
        require(tuple(map(Q, mirror["squared_costs"][i-1])) == (1, 1),
                "nonconstant baseline")
        result.append(f"({i},{t/1000:.3f})")
    return result


def price_plot():
    coords = coordinates()
    dots = "\n  ".join(r"\fill[pRust] "+x+r" ++(-1.6pt,-1.6pt) rectangle ++(3.2pt,3.2pt);"
                       for x in coords)
    return r"""\begin{figure}[ht]
\centering
\begin{tikzpicture}[pFigure,x=.726cm,y=.094cm]
  \foreach \t/\lab in {0/1,10/10^{10},20/10^{20},30/10^{30},40/10^{40}}{
     \draw[pGuide] (1,\t)--(16,\t);
     \node[anchor=east] at (.85,\t) {$\lab$};
  }
  \draw[pAxis] (1,0)--(1,40);
  \foreach \x in {1,...,16}{
     \draw[pAxis] (\x,0)--(\x,-1);
     \node[anchor=north] at (\x,-1.6) {$\x$};
     \fill[pTeal] (\x,0) circle (1.5pt);
  }
  \draw[pCurve] (1,0)--(16,0);
  \draw[pRust,line width=.9pt] plot coordinates {
    """ + " ".join(coords) + r"""
  };
  """ + dots + r"""
  \node[anchor=west,pHeader] at (1,44) {Squared cost $K_p^2$};
  \node[fill=white,pHeader,anchor=west] at (2.5,33.5) {\textcolor{pRust}{Cyclic assignment}};
  \node[fill=white,pHeader,anchor=west] at (9,5.1) {\textcolor{pTeal}{Reflected pairs}};
  \node[anchor=north] at (8.5,-6.2) {Packets in the smaller group, $p$};
\end{tikzpicture}
\caption{The same 256 roots, grouped two ways before the split.
On the logarithmic scale each square is within $0.001$ decades
of every value in its certified interval. The lower line is
exactly one at all 16 sizes. Lines connect successive sizes.}
\label{fig:filter}
\end{figure}
"""


def panel(case, label, shift):
    proof = read(HERE/"cases"/(case+".proof.json"))
    tree = iter(proof["trees"][1])
    out = [rf"\begin{{scope}}[xshift={shift}cm]"]
    # Integer grid of step 1/64. Keep the visible cuts through depth 12.
    def visit(depth, x, y, w, h):
        branch = next(tree)
        require(branch in ".*", "malformed tree")
        if depth <= 12 and (branch == "." or depth == 12):
            intensity = 4 + 3*depth
            out.append(rf"\path[fill=pTeal!{intensity},draw=white,line width=.35pt]"
                       rf" ({x},{y}) rectangle ({x+w},{y+h});")
        if branch == ".":
            return 1
        dx, dy = (w//2, 0) if depth % 2 == 0 else (0, h//2)
        return sum(visit(depth+1, x+i*dx, y+i*dy, w-dx, h-dy) for i in range(2))

    count = visit(0, 0, 0, 64, 64)
    require(next(tree, None) is None, "trailing cells")
    out.append(r"\draw[pAxis] (0,0) rectangle (64,64);")
    out.append(rf"\node[pHeader] at (32,70) {{{label}, {count} cells}};")
    for i, (x, y, _) in enumerate(proof["witnesses"][1:], 1):
        u,v = float(Q(x)*64), float(Q(y)*64)
        opts = r"\filldraw[fill=pRust,draw=white,line width=.55pt]"
        if i == 1:
            out.append(rf"{opts} ({u:.6f},{v:.6f}) circle (2.8pt);")
        else:
            out.append(rf"{opts} ({u-1.45:.6f},{v-1.45:.6f}) rectangle "
                       rf"({u+1.45:.6f},{v+1.45:.6f});")
    out.extend([r"\node[anchor=east] at (-1,0) {$0$};",
                r"\node[anchor=east] at (-1,32) {$y$};",
                r"\node[anchor=east] at (-1,64) {$1$};",
                r"\node[anchor=north] at (0,-1) {$0$};",
                r"\node[anchor=north] at (32,-2) {$x$};",
                r"\node[anchor=north] at (64,-1) {$1$};", r"\end{scope}"])
    return "\n".join(out)


def cover_plot():
    return (r"""\begin{figure}[ht]
\centering
\begin{tikzpicture}[pFigure,x=.066cm,y=.066cm]
""" + panel("cluster", "Clustered", 0) + "\n" + panel("spread", "Spread", 6.3) + r"""
\end{tikzpicture}
\caption{The two numerator covers for Figure~\ref{fig:packing}.
The darker the cell, the deeper the subdivision. Boundaries
are drawn through depth 12. The circle and square mark sampled
lower bounds for $p=1$ and $p=2$ respectively. Both splits
use the same cover in each panel.}
\label{fig:covers}
\end{figure}
""")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace generated TeX")
    args = parser.parse_args()
    for name, generate in [("filter.tex", price_plot), ("covers.tex", cover_plot)]:
        data = generate()
        path = TEX/name
        if args.write:
            path.write_text(data, encoding="utf-8")
        require(path.read_text(encoding="utf-8") == data, "stale figure " + name)
        print("Checked", name)
