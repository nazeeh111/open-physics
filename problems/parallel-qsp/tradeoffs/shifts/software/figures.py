"""Regenerate the article's vector illustrations from the formulas and checked examples.

Run without options to check the saved plot coordinates. Lines join the
displayed samples. Analytic bounds and certificates are separate from the plots.
"""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import log, sqrt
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


def exchange():
    w, H = 6.05, 2.52
    s = style
    for j in (0, 1):
        proof = read("line-" + str(j + 1) + ".proof.json")
        z = proof["input"]["sites"]
        pos = set(proof["upper"]) - set(proof["lower"])
        neg = set(proof["lower"]) - set(proof["upper"])
        if (pos, neg) != [({3}, set()), ({2, 4}, {3})][j]:
            raise ValueError("unexpected optimal assignment")
        dx = 0.68 + 7.67 * j
        s += node(
            dx + w / 2,
            H + 1.26,
            ["One new root", "Two in, one out"][j],
            "font=\\small\\bfseries,qink",
        )
        for i, (a, b) in enumerate(z):
            x = dx + w * float(Q(a))
            y = H + 0.63
            if i in pos:
                s += rf"\fill[qteal] ({x:.6f},{y:.5f}) circle (5.2pt);" + "\n"
                s += node(x, y, "$+$", "white")
            elif i in neg:
                s += (
                    rf"\fill[qred] ({x - 0.165:.6f},{y - 0.165:.5f}) rectangle ++(.33,.33);"
                    + "\n"
                )
                s += node(x, y, "$-$", "white")
            else:
                s += (
                    rf"\draw[qgray,line width=.75pt] ({x:.6f},{y:.5f}) circle (2.6pt);" + "\n"
                )
        s += axes(
            dx,
            w,
            H,
            [(0, "$0$"), (0.5, "$1/2$"), (1, "$1$")],
            [(1, "$0$"), (2 / 3, "$-1$"), (1 / 3, "$-2$"), (0, "$-3$")],
        )

        def value(x, j=j):
            t = (28 * x - 14) ** 2
            return 0.5 * log((t + 1) / 197 if j == 0 else (t - 31 + 320 / (t + 1)) / 289)

        d = sqrt(sqrt(320) - 1) / 28
        minima = [0.5 - d, 0.5 + d] if j else [0.5]
        X = sorted({k / 280 for k in range(281)} | set(minima))
        s += line([(dx + w * x, H * (1 + value(x) / 3)) for x in X])
        for x in minima:
            s += (
                rf"\fill[qteal] ({dx + w * x:.6f},{H * (1 + value(x) / 3):.6f}) circle (2.25pt);"
                + "\n"
            )
        s += node(
            dx + w / 2, -0.82, [r"$\exp(2M)=197$", r"$\exp(2M)=76.5139\ldots$"][j], "qink"
        )
    return (
        r"\begin{figure}[tbp]"
        + "\n"
        + s
        + end
        + r"""\caption{Changing the degree by one on seven sites.
Each symbol sits above the real part of its site. A plus adds
a root, a minus removes one and an open circle makes no change.
The curves are $S_\epsilon-\max S_\epsilon$.
Their depths are the log ranges $M$. The second choice
moves the largest dip away from the center and makes it shallower.}
\label{fig:exchange}
\end{figure}
"""
    )


def regimes():
    s = style
    s += r"""
\begin{scope}[x=2.10cm,y=1.02cm]

\foreach \y in {1,2,3,4}{
  \draw[qguide] (0,\y)--(4.25,\y);
  \node[left,qink] at (-.04,\y){$\y$};
}
\draw[qaxis] (0,4.25)--(0,0)--(4.25,0);
\foreach \x in {0,1,2,3,4}{
  \draw[qaxis] (\x,0)--(\x,-.09);
  \node[below,qink] at (\x,-.13){$\x$};
}
\draw[qfirst] (2,2)--(4.2,4.2);
\draw[qsecond] (2,2)--(3,2)--(4.2,2.8);
\draw[qink,line width=1.15pt] (0,2)--(2,2);
\fill[qteal] (2,2) circle (2.2pt);
\fill[qred] (3,2) circle (2.2pt);
\node[rotate=90,qink] at (-.59,2.14){Log range divided by $\log\log N$};
\node[qink] at (2.1,-.89){Budget scale $\log(N/b)/\log\log N$};
\end{scope}
\draw[qfirst] (9.44,3.76)--(10.19,3.76);
\node[right,qink] at (10.31,3.76){$C>2$};
\draw[qsecond] (9.44,2.79)--(10.19,2.79);
\node[right,qink] at (10.31,2.79){$C=2$};
\draw[qink,line width=1.15pt] (9.44,1.81)--(10.19,1.81);
\node[right,qink] at (10.31,1.81){Both limits agree};
\node[right,qink] at (9.34,.53){$C<2$ has limit zero.};
"""
    return (
        r"\begin{figure}[tbp]"
        + "\n"
        + s
        + end
        + r"""\caption{The degree difference is one. Along a sequence with
budget scale tending to $s\ge0$, the limit for $C>2$ is $\max(2,s)$.
At $C=2$ the limit is $\max(2,2s/3)$. Both curves are flat
until the budget becomes small enough to affect the leading term.
The horizontal scale increases as the budget decreases.}
\label{fig:regimes}
\end{figure}
"""
    )


def levels():
    s = style
    s += r"""
\node[anchor=west,qink] at (0,3.62){Generation};
\node[anchor=west,qink] at (2.9,3.62){Parent cells and removed intervals};
"""
    # An illustration of the recursion, not asymptotic parameter choices.
    intervals = [(0.0, 0.5), (0.5, 1.0)]
    for i in range(3):
        y = 2.87 - 1.07 * i
        s += node(1, y, str(i + 1), "qink")
        next_level = []
        for a, b in intervals:
            l = 2.9 + 11.55 * a
            r = 2.9 + 11.55 * b
            center = (l + r) / 2
            dx = (r - l) * 0.12
            s += line([(l, y), (r, y)], "qaxis")
            s += line([(l, y - 0.10), (l, y + 0.10)], "qaxis")
            s += line([(r, y - 0.10), (r, y + 0.10)], "qaxis")
            s += line([(center - dx, y), (center + dx, y)], "draw=qred,line width=2.45pt")
            s += line([(center, y + 0.075), (center, y + 0.08 + 0.22 * dx)], "qgray,dotted")
            s += (
                rf"\fill[qteal] ({center:.6f},{y + 0.08 + 0.22 * dx:.6f}) circle (2.15pt);"
                + "\n"
            )
            m = (a + b) / 2
            next_level.extend([(a, m - 0.12 * (b - a)), (m + 0.12 * (b - a), b)])
        intervals = next_level
    s += r"""
\draw[qred,line width=2.45pt] (3.5,-.01)--(4.45,-.01);
\node[right,qink] at (4.57,-.01){Removed interval};
\fill[qteal] (9.8,-.01) circle (2.15pt);
\node[right,qink] at (9.93,-.01){Associated site};
"""
    return (
        r"\begin{figure}[tbp]"
        + "\n"
        + s
        + end
        + r"""\caption{How the lower example creates several scales. In each
cell remove the middle fraction and place a site above its center.
Repeat in the two remaining portions. Only two children and three
generations are shown. The proof uses many children and places the
sites at heights proportional to the removed lengths.}
\label{fig:levels}
\end{figure}
"""
    )


if __name__ == "__main__":
    write({"exchange": exchange(), "regimes": regimes(), "levels": levels()})
