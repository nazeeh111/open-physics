"""Recreate the vector figures from the published count and profile tables."""

import csv
from math import fsum, log, pi
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

STYLE = r"""\begin{figure}[tbp]
\centering
\begin{tikzpicture}[font=\footnotesize,x=1cm,y=1cm,every node/.style={inner sep=1.4pt}]
\definecolor{ink}{RGB}{18,42,64}
\definecolor{teal}{RGB}{0,99,101}
\definecolor{brick}{RGB}{170,58,24}
\tikzset{rule/.style={draw=black!29,line width=.38pt},
   guide/.style={draw=black!13,line width=.36pt},
   active/.style={draw=teal,line width=1pt,line join=round},
   other/.style={draw=brick,line width=1pt,dash pattern=on 3pt off 1.8pt}}
"""


def table(name):
    with (ROOT / "cases" / name).open(newline="") as f:
        return list(csv.DictReader(f))


def point(x, y):
    return f"({x:.5f},{y:.5f})"


def path(points, style):
    return (
        r"\draw["
        + style
        + "] plot coordinates {\n"
        + "\n".join(point(x, y) for x, y in points)
        + "\n};"
    )


def node(x, y, text, opt=""):
    return (
        "\\node[ink" + ("," + opt if opt else "") + "] at " + point(x, y) + " {" + text + "};"
    )


def dot(x, y, color, radius=1.55):
    return f"\\fill[{color}] " + point(x, y) + f" circle ({radius}pt);"


def moves():
    s = [STYLE]
    s.append(node(3.16, 4.68, "Which copies move?", r"font=\small\bfseries"))
    s.append(node(11.15, 4.68, "Cost of each split", r"font=\small\bfseries"))
    for x, label in [(1.2, "Split"), (3.52, "$a$"), (4.8, "$b$"), (6.08, "$1$")]:
        s.append(node(x, 4.02, label))
    for y in [3.73, 2.24, 0.73]:
        s.append(path([(0.12, y), (6.55, y)], "rule"))
    for y, step, label in [(2.99, 0, "Initial"), (1.48, 3, "Best")]:
        at = [(3.52, 1 + step, -step), (4.8, -step, step)]
        s.append(node(1.17, y + 0.21, label, r"font=\bfseries"))
        s.append(node(1.17, y - 0.23, f"$t={step}$"))

        def shown(v):
            return "$L" + (f"{v:+d}" if v else "") + "$"

        for x, h, l in at:
            for yy, num in [(y + 0.29, h), (y - 0.29, l)]:
                s.append(node(x, yy, shown(num), "text=teal" if step else ""))
        s.extend((node(6.08, y + 0.29, "$0$"), node(6.08, y - 0.29, "$1$")))
    s.append(node(3.32, 0.25, "Two factors in each split"))
    x = lambda t: 8.40 + 0.85 * t
    y = lambda z: 0.73 + (z - 2.0) * 0.94
    for j in range(2, 6):
        s.append(path([(x(0), y(j)), (x(7), y(j))], "guide" if j > 2 else "rule"))
        s.append(node(8.31, y(j), "$10^{" + str(j) + "}$", "left"))
    for j in range(8):
        s.append(node(x(j), 0.40, str(j)))
    s.append(node(11.4, -0.12, "Number of exchanges $t$"))
    data = sorted(
        (int(row["t"]), float(row["log_lower"]) / log(10))
        for row in table("moves.csv")
        if int(row["t"]) >= 0
    )
    coords = [(x(t), y(z)) for t, z in data]
    s.append(path(coords, "active"))
    for i, c in enumerate(coords):
        s.append(dot(c[0], c[1], "brick" if i == 3 else "teal", 2.2 if i == 3 else 1.6))
    s.append(node(coords[0][0] + 0.19, coords[0][1] + 0.06, r"$171{,}657$", "right"))
    s.append(node(coords[3][0], coords[3][1] - 0.09, r"$433$", "below,text=brick"))
    s.append(r"""\end{tikzpicture}
\caption{Changing six of more than four trillion root assignments.
Each row on the left gives one factor's multiplicities. In one
exchange the first factor receives an $a$ in return for a $b$.
The right panel shows $K$ for nonnegative $t$ on a logarithmic
scale. Labels are rounded to the nearest integer. The certificate
also rules out improvement in the reverse direction.}
\label{fig:moves}
\end{figure}""")
    return "\n".join(s) + "\n"


def curves():
    s = [STYLE]
    s.append(node(3.66, 4.82, "How the exponent falls", r"font=\small\bfseries"))
    s.append(node(11.51, 4.82, "When the minimum begins", r"font=\small\bfseries"))
    tx = lambda t: 0.7 + 1.02 * t
    ty = lambda v: 0.76 + 3.37 * v
    for i in range(6):
        s.append(node(tx(i), 0.48, str(i)))
    s.append(node(3.32, -0.03, "Normalized budget $t$"))
    for j in range(5):
        s.append(path([(tx(0), ty(j / 4)), (tx(5), ty(j / 4))], "rule" if j == 0 else "guide"))
        s.append(node(0.60, ty(j / 4), ["$0$", "$1/4$", "$1/2$", "$3/4$", "$1$"][j], "left"))
    rows = table("corners.csv")

    def corners(m):
        return [(0.0, 1.0)] + [
            (float(r["t_upper"]), float(r["value_upper"])) for r in rows if int(r["m"]) == m
        ]

    for m, color, style in [
        (2, "brick", "other"),
        (4, "ink", "draw=ink,line width=.95pt,densely dotted"),
        (12, "teal", "active"),
    ]:
        curve = corners(m) + [(5, 1 / m)]
        z = [(tx(t), ty(v)) for t, v in curve]
        s.append(path(z, style))
        for u, v in z[1:-1]:
            s.append(dot(u, v, color, 1.33))
        s.append(node(tx(5) + 0.07, ty(1 / m), f"$m={m}$", f"right,text={color}"))
    s.append(node(3.05, 3.64, r"$\Phi_m(t)$", "text=ink"))
    x = lambda m: 8.55 + 0.48 * m
    y = lambda v: 0.76 + 0.615 * v
    for j in range(6):
        s.append(path([(x(0), y(j)), (x(12), y(j))], "rule" if j == 0 else "guide"))
        s.append(node(x(0) - 0.12, y(j), str(j), "left"))
    for m in (0, 3, 6, 9, 12):
        s.append(node(x(m), 0.48, str(m)))
    s.append(node(x(6), -0.03, "Frequent sites $m$"))
    cat = fsum((-1) ** l / (2 * l + 1) ** 2 for l in range(20000))
    s.append(path([(x(0), y(0)), (x(12), y(12 * pi / (8 * cat)))], "other"))
    for m in range(2, 13):
        s.append(dot(x(m), y(corners(m)[-1][0]), "teal", 1.92))
    s.append(path([(8.77, 4.06), (9.39, 4.06)], "other"))
    s.append(node(9.53, 4.06, r"$\pi m/(8G)$", "right"))
    s.append(dot(9.10, 3.50, "teal", 1.92))
    s.append(node(9.53, 3.50, r"$\tau_m$", "right"))
    s.append(r"""\end{tikzpicture}
\caption{The exponent in the examples, as a fraction of its
initial value. The dots on the left show corners of the
piecewise linear optimum. On the right, compare the first
budget attaining $1/m$ with its leading term. Here $G$ is
Catalan's constant. Section~\ref{sec:budgetcert} gives the
certificates.}
\label{fig:curves}
\end{figure}""")
    return "\n".join(s) + "\n"


def peaks():
    L = 16
    eps = 0.5 * log(L) / L

    def q(x):
        return x**3 - 0.75 * x + (eps / 6) * (x * x + x / 2 - 0.25)

    a, b = 0.75, 1.0
    for _ in range(70):
        c = (a + b) / 2
        if q(c) < 0:
            a = c
        else:
            b = c
    c = (a + b) / 2

    def bare(x):
        return abs(q(x) / q(-1)) ** L

    def full(x):
        return bare(x) * (abs((x - c) * (1 - x)) / (2 * (1 + c))) ** 0.5

    s = [STYLE]
    for off, label, f, top, color in [
        (0, "Before the extra roots", bare, 4, "brick"),
        (7.6, "With the extra roots", full, 1, "teal"),
    ]:
        s.append(node(3.75 + off, 4.39, label, r"font=\small\bfseries"))

        def cx(v, off=off):
            return off + 3.75 + 3.06 * v

        def cy(v, top=top):
            return 0.60 + 3.09 * v / top

        for value in (0, 0.5 * top, top):
            s.append(
                path(
                    [(cx(-1), cy(value)), (cx(1), cy(value))], "rule" if not value else "guide"
                )
            )
            s.append(
                node(
                    cx(-1) - 0.06,
                    cy(value),
                    "$" + str(int(value) if value != 0.5 else "1/2") + "$",
                    "left",
                )
            )
        for v in (-1, -0.5, 0, 0.5, 1):
            xlabels = {-1: "-1", -0.5: "-1/2", 0: "0", 0.5: "1/2", 1: "1"}
            s.append(node(cx(v), 0.24, "$" + xlabels[v] + "$"))
        xs = sorted(
            set(
                [i / 180 for i in range(-180, 181)]
                + [sign * (1 - i / 3600) for sign in (-1, 1) for i in range(91)]
            )
        )
        s.append(
            path(
                [(cx(v), cy(f(v))) for v in xs], f"draw={color},line width=1pt,line join=round"
            )
        )
        for v in (-1, 1):
            s.append(dot(cx(v), cy(f(v)), color, 1.72))
    s.append(r"""\end{tikzpicture}
\caption{Raising one peak and then suppressing it, with $m=3$,
$k=2$ and $L=16$. Left, $|Q_\epsilon(x)/Q_\epsilon(-1)|^L$.
Right, $|P(x)/P(-1)|^{1/k}$. Both vertical scales start at zero
but their upper limits differ. Adding the root at $1$ and
one extra copy of the rightmost frequent root changes which
end controls the norm.}
\label{fig:raising}
\end{figure}""")
    return "\n".join(s) + "\n"


def support():
    import json
    from fractions import Fraction

    rows = [json.loads(t) for t in (ROOT / "cases" / "m04.jsonl").read_text().splitlines()]
    s = [STYLE]
    for j, (t, title) in enumerate(
        [("1/2", "Two sites"), ("3/4", "Three sites"), ("5/4", "Four sites")]
    ):
        left = 0.30 + 5.03 * j
        (r,) = [r for r in rows if Fraction(r["t"]) == Fraction(t)]
        values = [float(Fraction(v)) for v in r["alpha"]]
        if sum(v != 0 for v in values) != j + 2:
            raise ValueError("support")
        s.append(node(left + 2, 4.65, title, r"font=\small\bfseries"))
        s.append(node(left + 2, 4.03, "$t=" + t + "$"))
        for level in [-0.5, 0.0, 0.5]:
            y = 2.18 + level * 2.92
            s.append(path([(left, y), (left + 4, y)], "rule" if level == 0 else "guide"))
            if j == 0:
                s.append(
                    node(
                        left - 0.05, y, {-0.5: "$-1/2$", 0: "$0$", 0.5: "$1/2$"}[level], "left"
                    )
                )
        for i, value in enumerate(values):
            x = left + 0.50 + i
            y = 2.18 + value * 2.92
            color = "teal" if value > 0 else "brick"
            if value:
                s.append(path([(x, 2.18), (x, y)], "draw=" + color + ",line width=4.2pt"))
            else:
                s.append(dot(x, 2.18, "black!50", 1.5))
            s.append(node(x, 0.11, str(i + 1)))
    s.append(r"""\end{tikzpicture}
\caption{Which counts change when $m=4$? The bars show the
signed coefficients $\alpha_i$, in order from the frequent root
closest to $1$. A dot denotes zero. The three budgets lie
strictly inside successive segments of $\Phi_4$. The values
are from the rational witnesses in Section~\ref{sec:budgetcert}.}
\label{fig:support}
\end{figure}""")
    return "\n".join(s) + "\n"


def render():
    return {"moves": moves(), "comparison": curves(), "peaks": peaks(), "support": support()}


if __name__ == "__main__":
    tex = ROOT.parent if ROOT.name == "anc" else ROOT
    for name, src in render().items():
        if (tex / f"{name}.tex").read_bytes() != src.encode("utf-8"):
            raise ValueError(f"Figure differs: {name}")
        print("Checked", name, len(src.encode("utf-8")))
