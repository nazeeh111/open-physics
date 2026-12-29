"""Recreate the vector figures from the published example, peak formulas and certified results."""

import json
from math import log, sqrt
from pathlib import Path

from overlap import branches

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


def example():
    data = json.loads((ROOT / "cases" / "endpoint.proof.json").read_text())
    report = data["report"]
    out = [STYLE]
    out.append(node(3.34, 4.34, "Positive interior root", r"font=\small\bfseries"))
    out.append(node(11.33, 4.34, "Amplitude cost $K$", r"font=\small\bfseries"))
    mats = [data["witness"]["plans"]["cyclic"], report["chosen"]["rows"]]
    rows = [sorted(m, key=lambda r: r[-1], reverse=True) for m in mats]
    if [row[2:] for row in rows[0]] != [row[2:] for row in rows[1]]:
        raise ValueError("The endpoint copies moved")
    for x, title in [(1.2, "Slot holds"), (3.9, "Cyclic"), (5.8, "Optimal")]:
        out.append(node(x, 3.51, title))
    for y in (3.11, 0.78):
        out.append(path([(0.14, y), (6.70, y)], "rule"))
    for j in range(3):
        y = 2.67 - 0.73 * j
        out.append(node(1.22, y, "$+1$" if rows[0][j][-1] else "$-1$"))
        for i, x in enumerate((3.9, 5.8)):
            val = rows[i][j][1] - 50000000
            out.append(
                node(x, y, "$" + (f"{val:+d}" if val else "0") + "$", "text=teal" if i else "")
            )
    out.append(node(3.33, 0.27, "Differences from $50$ million"))
    x = lambda cost: 9.72 + cost * 0.322
    for j in (0, 5, 10, 15):
        out.append(path([(x(j), 0.78), (x(j), 3.94)], "rule" if j == 0 else "guide"))
        out.append(node(x(j), 0.38, "$1$" if not j else "$10^{" + str(j) + "}$"))
    for j, (label, key) in enumerate(
        [
            ("Cyclic", "cyclic"),
            ("Trial 1", "baseline"),
            ("Trial 2", "transfer"),
            ("Optimal", None),
        ]
    ):
        logk = float((report["plans"][key] if key else report["minimum"])["log_K"][0])
        y = 3.55 - 0.788 * j
        out.append(node(9.49, y, label, "left"))
        color = ("brick", "ink", "ink", "teal")[j]
        out.append(
            path([(x(0), y), (x(logk / log(10)), y)], "draw=" + color + ",line width=1.3pt")
        )
        out.append(dot(x(logk / log(10)), y, color, 2.35))
    out.append(r"""\end{tikzpicture}
\caption{Four splits of a polynomial of degree $300$ million.
Left, the endpoint copies stay in the same slots. Moving eight
copies of the positive interior root out of the first slot, and
eight of the other root into it, changes the cyclic split to an
optimum. Right, the logarithmic axis includes two trials that
place both endpoint types in one slot. The optimal ratio is
$18.02444$ to five decimal places. The rows are reordered to put the slot with $+1$ first.}
\label{fig:example}
\end{figure}""")
    return "\n".join(out) + "\n"


def overlap():
    out = [STYLE]
    out.append(node(4.46, 4.88, "Least leading cost", r"font=\small\bfseries"))
    out.append(node(12.24, 4.88, "Endpoint copies", r"font=\small\bfseries"))
    x = lambda step: 1.1 + step * (7.48 / 24)
    y = lambda height: 0.7 + height * (3.53 / 48)
    for tick, label in [(0, "0"), (18, "1/2"), (24, "2/3"), (36, "1"), (48, "4/3")]:
        out.append(path([(x(0), y(tick)), (x(24), y(tick))], "rule" if not tick else "guide"))
        out.append(node(x(0) - 0.05, y(tick), "$" + label + "$", "left"))
    for tick, label in [(0, "0"), (6, "1/6"), (12, "1/3"), (15, "5/12"), (24, "2/3")]:
        out.append(node(x(tick), 0.32, "$" + label + "$"))
    out.append(node(x(12), -0.17, r"Allowed imbalance $d$"))
    costs = [branches(3, 1, i, 36) for i in range(25)]
    for branch, style in [(0, "other"), (1, "draw=ink, densely dotted, line width=1pt")]:
        out.append(path([(x(i), y(row[branch])) for i, row in enumerate(costs)], style))
    out.append(
        path([(x(i), y(min(row))) for i, row in enumerate(costs)], "active,line width=1.35pt")
    )
    for i in (6, 12, 15, 24):
        out.append(dot(x(i), y(min(costs[i])), "teal", 2))
    out.append(node(x(17) + 0.08, y(31), "Plateau"))
    out.append(path([(x(16), y(28)), (x(13.6), y(18.45))], "draw=black!60,line width=.45pt"))
    for j, (title, style, slots) in enumerate(
        [
            (
                "Together",
                "draw=ink, densely dotted,line width=1pt",
                ["$-1,+1$", "$+1$", r"$\varnothing$"],
            ),
            ("Separate", "other", ["$-1$", "$+1$", "$+1$"]),
        ]
    ):
        yy = 4.07 - 1.84 * j
        out.append(path([(10.42, yy), (11.36, yy)], style))
        out.append(node(11.55, yy, title, "right"))
        for i, txt in enumerate(slots):
            xx = 10.34 + 1.78 * i
            out.append(
                path(
                    [
                        (xx - 0.76, yy - 0.35),
                        (xx - 0.76, yy - 1.07),
                        (xx + 0.76, yy - 1.07),
                        (xx + 0.76, yy - 0.35),
                    ],
                    "rule",
                )
            )
            out.append(node(xx, yy - 0.70, txt))
    out.append(path([(10.61, 0.27), (11.6, 0.27)], "active,line width=1.35pt"))
    out.append(node(11.73, 0.27, "Best choice", "right"))
    out.append(r"""\end{tikzpicture}
\caption{The power in \eqref{tr:three} with three slots and
one copy of $-1$. Read from left to right as the budget grows,
starting with $D\ge1/2$ and $d$ close to zero. Keeping two
endpoint copies together works best until $5/12$. Switching
their placement breaks the plateau. The empty slot symbol means
there is no endpoint copy in that factor.}
\label{fig:overlap}
\end{figure}""")
    return "\n".join(out) + "\n"


def peaks():
    p = 12
    eps = log(p) / p
    half = sqrt((eps / 24) ** 2 + 0.5 - eps / 8)
    a, b = -eps / 24 - half, -eps / 24 + half
    out = [STYLE]
    for t, limit in enumerate((12, 2, 1.5)):
        left = 0.78 + 5.20 * t
        x = lambda u, left=left: left + 1.95 * (1 + u)
        y = lambda v, limit=limit: 0.75 + v * 2.92 / limit
        out.append(
            node(
                x(0),
                4.21,
                "$" + str(p - t) + r"$ left, $" + str(p + t) + r"$ right",
                r"font=\small\bfseries",
            )
        )
        for tick in (0, limit / 2, limit):
            out.append(
                path([(x(-1), y(tick)), (x(1), y(tick))], "rule" if not tick else "guide")
            )
            out.append(node(left - 0.05, y(tick), f"{tick:g}", "left"))
        for val in (-1, 0, 1):
            out.append(node(x(val), 0.39, f"${val}$"))
        # Squared spacing near each endpoint.
        grid = [-1 + (i / 114) ** 2 for i in range(114)] + [
            1 - (i / 114) ** 2 for i in range(114, -1, -1)
        ]
        points = [
            (x(u), y(abs((u + 1) * (u - a) ** (p - t) * (u - b) ** (p + t)) * 2**p * p**0.25))
            for u in grid
        ]
        if max(v for _, v in points) > y(limit):
            raise ArithmeticError("Vertical range")
        out.append(path(points, "active"))
        out.append(dot(*points[-1], "brick", 1.8))
    out.append(r"""\end{tikzpicture}
\caption{A single transfer changes which peak is highest.
Use \eqref{tr:family} with $k=3,r=1,p=12$. The slot contains
one copy of $-1$. Moving from left to right, replace one
copy of $z_-$ by $z_+$ at each step. The dot marks $x=1$.
The panels show $2^p p^{1/4}|P_j(x)|$ on different vertical
scales. The three tests describe the asymptotic cost and the
curves illustrate the shape at finite degree.}
\label{fig:three-peaks}
\end{figure}""")
    return "\n".join(out) + "\n"


def moving():
    out = [STYLE]
    for xx, title in [(3.56, "Location of the peak"), (11.54, "Total pricing error")]:
        out.append(node(xx, 4.38, title, r"font=\small\bfseries"))
    for panel in range(2):
        left = (0.96, 8.85)[panel]
        x = lambda step, left=left: left + step * 5.69 / 6
        top = (0.20, 140)[panel]
        y = lambda val, top=top: 0.76 + val * 3.04 / top
        for val in (0, 0.05, 0.1, 0.15, 0.2) if not panel else (0, 35, 70, 105, 140):
            out.append(path([(x(0), y(val)), (x(6), y(val))], "guide" if val else "rule"))
            out.append(node(left - 0.05, y(val), f"{val:g}", "left"))
        for step in (0, 2, 4, 6):
            out.append(node(x(step), 0.40, "$" + str(2 ** (6 + step)) + "$"))
        out.append(node(x(3), -0.09, r"$H=\log m$"))
        pts = []
        for j in range(121):
            H = 64 * 2 ** (j / 20)
            eta = 1 / sqrt(H + 25)
            V = lambda u, eta=eta: (u + 1 / 3) ** 2 + 2 / 9 - 2 * eta**2
            diff = log(1 - eta) - 0.5 * log(V(eta) / V(0))
            pts.append((x(j / 20), y(H * abs(diff) if panel else eta)))
        out.append(path(pts, "other" if panel else "active"))
        for xx, yy in pts[::20]:
            out.append(dot(xx, yy, "brick" if panel else "teal"))
    out.append(r"""\end{tikzpicture}
\caption{Why the price must follow the maximum in
Remark~\ref{rem:four-moving}. As $H$ doubles, the maximizer
$\eta$ approaches the endpoint $0$. For $H$ transfers, using
$0$ in place of $\eta$ gives an error
$H|g_\eta(\eta)-g_\eta(0)|$ that grows without bound.
The horizontal scales are logarithmic.}
\label{fig:moving}
\end{figure}""")
    return "\n".join(out) + "\n"


def collapse(points):
    output = []
    for x, y in points:
        if len(output) >= 2:
            (x0, y0), (x1, y1) = output[-2:]
            if abs((x1 - x0) * (y - y1) - (y1 - y0) * (x - x1)) < 1e-10:
                output.pop()
        output.append((x, y))
    return output


def winners(t):
    """Return both the continuous worst price and a maximizing proportion."""
    if t <= 0.25:
        x = (2 + t) / 6
        return max((3 * x * x - t, x), (9 / 32 - t / 4 + t * t / 2, 3 / 8 + t / 2))
    x = min(t, (1 - 2 * t + sqrt(1 - t + t * t)) / 3)
    first = (2 * x * (x + t) * (1 - x - t), x)
    if t >= 0.5:
        return first
    lo, hi = 0, 0.5 - t
    for _ in range(65):
        y = (lo + hi) / 2
        if 4 * y * (t + y) ** 2 < (4 * t - 1) * t * t:
            lo = y
        else:
            hi = y
    return max(first, (0.5 - 2 * y * y - t + (4 * t - 1) * t * y / (t + y), 0.5 - y))


def familyplot():
    out = [STYLE]
    t1 = (sqrt(6) - 2) / 4
    l, r = 3 / 8, 0.39
    for _ in range(64):
        mid = (l + r) / 2
        if winners(mid)[1] > mid:
            l = mid
        else:
            r = mid
    t2 = (l + r) / 2
    for col in range(2):
        x = lambda t, col=col: 1.04 + 7.81 * col + 6.06 * t
        y = lambda u, col=col: 0.81 + (7.2 if col else 10.8) * u
        title = "Worst exponent per slot" if not col else "Maximizing proportion"
        out.append(node(x(0.5), 5.02, title, r"font=\small\bfseries"))
        h = 0.5 if col else 1 / 3
        for v, name in (
            [(0, "0"), (0.25, r"1/4"), (0.5, "1/2")]
            if col
            else [(0, "0"), (0.125, "1/8"), (0.25, "1/4"), (1 / 3, "1/3")]
        ):
            out.append(path([(x(0), y(v)), (x(1), y(v))], "rule" if not v else "guide"))
            out.append(node(x(0) - 0.08, y(v), "$" + name + "$", "left"))
        for v, s in [(0, "0"), (0.25, "1/4"), (0.5, "1/2"), (0.75, "3/4"), (1, "1")]:
            out.append(node(x(v), y(0) - 0.05, "$" + s + "$", "below"))
            if v in (0, 0.25, 1):
                out.append(path([(x(v), y(0)), (x(v), y(h))], "rule" if not v else "guide"))
        for v in [t1, t2]:
            out.append(
                path(
                    [(x(v), y(0)), (x(v), y(h))],
                    "draw=brick!75,dash pattern=on 2pt off 2pt,line width=.5pt",
                )
            )
        for l, r in [(0, t1), (t1, 0.25), (0.25, t2), (t2, 1)]:
            pts = []
            for i in range(91):
                t = l + (r - l) * i / 90
                v = winners(min(r - 1e-9, max(l + 1e-9, t)))[col]
                pts.append((x(t), y(v)))
            out.append(path(collapse(pts), "active,line width=1.22pt"))
            if col:
                if l in (t1, t2):
                    out.append(dot(*pts[0], "brick"))
                if r in (t1, t2):
                    out.append(dot(*pts[-1], "brick"))
        out.append(
            node(x(0.79), y(h * 0.85), r"$r/k$" if col else r"$E_\infty(\rho)$", "text=teal")
        )
        out.append(node(x(0.5), 0.04, r"Normalized budget $\rho$"))
    out.append(r"""\end{tikzpicture}
\caption{How the worst member of the family changes.
On the left the leading exponent per slot decreases continuously
as the allowed imbalance increases. On the right the maximizing
share of the less frequent endpoint jumps twice, near $0.112$ and
$0.389$ on the budget axis. At the dashed lines the two choices
give the same cost. At $\rho=1$ every share costs zero.
The curves use the continuous relaxation, with $D\ge1/2$.}
\label{fig:familyplot}
\end{figure}""")
    return "\n".join(out) + "\n"


def phase(k, r, t):
    """Equation for J on one period, sampling k=2 or 3 with r=1."""
    if r != 1 or k not in (2, 3):
        raise ValueError("unexpected pair")
    L = log(2.0)
    U = 1 + 2 * L
    g = log(3 + 2 * sqrt(2))

    def subtotal(m, s):
        i, j = divmod(m, s)

        def cost(n):
            z = g * (n - (k - s) * t)
            return max(L - z, 0, z - U)

        return (s - j) * cost(i) + j * cost(i + 1)

    return min(subtotal(m, r) + subtotal(m, k - r) for m in range(-4, 9))


def oscillations():
    out = [STYLE]
    for col, k in enumerate((2, 3)):
        x = lambda t, col=col: 1.13 + 7.76 * col + 5.97 * t
        height = 0.08 if not col else 1
        y = lambda u, height=height: 0.82 + 3.12 * u / height
        title = rf"$k={k}$ slots, $r=1$"
        out.append(node(x(0.5), 4.44, title, r"font=\small\bfseries"))
        for v in (0, height / 2, height):
            out.append(path([(x(0), y(v)), (x(1), y(v))], "rule" if v == 0 else "guide"))
            out.append(node(x(0) - 0.05, y(v), f"{v:g}", "left"))
        for v, s in [(0, "0"), (0.25, "1/4"), (0.5, "1/2"), (0.75, "3/4"), (1, "1")]:
            out.append(node(x(v), y(0) - 0.05, "$" + s + "$", "below"))
            out.append(path([(x(v), y(0)), (x(v), y(height))], "rule" if not v else "guide"))
        pts = collapse([(x(i / 2000), y(phase(k, 1, i / 2000))) for i in range(2001)])
        out.append(path(pts, "active,line width=1.25pt"))
        high = max(pts, key=lambda p: p[1])
        out.append(dot(*high, "brick", 1.75))
        if not col:
            out.append(node(x(0.50), y(0.06), r"$J_{\max}\approx 0.070$", "left,text=brick"))
        else:
            out.append(node(x(0.94), y(0.88), r"$0.842$", "left,text=brick"))
        out.append(node(x(0.5), 0.03, r"Fraction of one period"))
    out.append(r"""\end{tikzpicture}
\caption{Even the unrestricted optimum can oscillate.
The horizontal coordinate is $\ell/(gk)$ modulo one.
Both panels show $J(\ell)$, which here gives $\log\mathcal K(P)$
up to a vanishing error. The panels use different vertical scales.
For two slots the price is near zero for most of the period.
For three, the need to match the two group totals is more costly.}
\label{fig:oscillations}
\end{figure}""")
    return "\n".join(out) + "\n"


def render():
    return {
        "example": example(),
        "overlap": overlap(),
        "peaks": peaks(),
        "moving": moving(),
        "familyplot": familyplot(),
        "oscillations": oscillations(),
    }


if __name__ == "__main__":
    tex = ROOT.parent if ROOT.name == "anc" else ROOT
    for name, src in render().items():
        if (tex / f"{name}.tex").read_bytes() != src.encode("utf-8"):
            raise ValueError(f"Figure differs: {name}")
        print("Checked", name, len(src.encode("utf-8")))
