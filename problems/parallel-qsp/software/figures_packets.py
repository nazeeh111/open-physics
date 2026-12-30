"""Regenerate the manuscript's vector plots from mathematical definitions and certified rows."""

from csv import DictReader
from math import exp, log10, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
HEAD = r"""\begin{figure}[tbp]
\centering
\begin{tikzpicture}[x=1pt,y=1pt,font=\sffamily\footnotesize,
      text=ink,line cap=round,line join=round,every node/.style={inner sep=1.6pt}]"""
END = r"\end{tikzpicture}"


def xy(x, y):
    return f"({x:.3f},{y:.3f})"


def draw(coords, style="leader"):
    return rf"\draw[{style}] " + " -- ".join(xy(x, y) for x, y in coords) + ";"


def plot(coords, style="hot"):
    d = [xy(x, y) for x, y in coords]
    return (
        rf"\draw[{style}] plot coordinates {{"
        + "\n"
        + "\n".join(" ".join(d[i : i + 4]) for i in range(0, len(d), 4))
        + "\n};"
    )


def label(x, y, s, fmt=""):
    return rf"\node[{fmt}] at {xy(x, y)} {{{s}}};"


def dot(x, y, r=2.5, c="ember", open_dot=False):
    return (
        r"\draw[draw="
        + c
        + ",line width=.85pt,fill="
        + ("white" if open_dot else c)
        + "] "
        + xy(x, y)
        + rf" circle ({r}pt);"
    )


def canvas(width, height):
    return [HEAD, rf"\path[use as bounding box] (0,0) rectangle ({width},{height});"]


def axes(g, x, y, w, h, m, xt, yt):
    for t, s in yt:
        g.append(draw([(x, y + t * h), (x + w, y + t * h)], "guide"))
        g.append(label(x - 4, y + t * h, s, "anchor=east,text=stone"))
    for t, s in xt:
        a = x + w * t / m
        g.append(draw([(a, y), (a, y - 3)]))
        g.append(label(a, y - 5, s, "anchor=north,text=stone"))
    g.append(draw([(x, y + h), (x, y), (x + w, y)]))


def finish(g, caption, key):
    return "\n".join(
        [*g, END, r"\caption{" + caption + r"}\label{fig:" + key + "}", r"\end{figure}"]
    )


def zero(f):
    l, h = 0, 2
    for _ in range(80):
        x = (l + h) / 2
        if f(x) > 0:
            h = x
        else:
            l = x
    return h


def strip():
    g = canvas(414, 226)
    g += [
        label(0, 219, r"\bfseries A\quad The strip and its exceptions", "anchor=west"),
        draw([(15, 183), (403, 183)], "leader,->"),
        draw([(208, 206), (208, 158)], "guide"),
    ]
    a = 170 / sqrt(2)
    g.append(rf"\fill[ocean!8] {xy(208 - a, 161)} rectangle {xy(208 + a, 205)};")
    g.append(draw([(38, 183), (378, 183)], "leader"))
    for sign in (-1, 1):
        x = 208 + sign * a
        g.append(draw([(x, 161), (x, 205)], "draw=ocean,line width=.7pt"))
        g.append(
            label(x, 154, "$" + ("-" if sign < 0 else "") + r"1/\sqrt 2$", "text=ocean")
        )
    for x, t in ((38, "$-1$"), (208, "$0$"), (378, "$1$")):
        g.append(draw([(x, 183), (x, 179)]))
        g.append(label(x, 168, t))
    for x, y in (
        (125, 186),
        (166, 170),
        (102, 173),
        (142, 195),
        (190, 201),
        (180, 182),
        (235, 189),
        (263, 196),
        (247, 172),
        (299, 178),
        (312, 195),
        (278, 183),
    ):
        g.append(dot(x, y, 1.85, "ocean"))
    for x, y in ((42, 183), (47, 187), (374, 182)):
        g.append(dot(x, y, 2.55))
    g.extend(
        [
            label(43, 200, "two", "text=ember"),
            label(374, 200, "one", "text=ember"),
            label(
                207,
                137,
                r"\bfseries B\quad The maximizing three-root example, magnified at each end",
            ),
            label(110, 118, r"Left\quad $x=-1+t/n$", "text=ocean"),
            label(322, 118, r"Right\quad $x=1-t/n$", "text=ember"),
        ]
    )
    b = zero(lambda v: (v - 1) * exp(2 * v) - v - 1)
    c = zero(lambda v: v * v + 1 - b * b - 2 * (1 + b) * exp(-1 - v - b))
    q = sqrt(b * b - 1)
    for x, s, roots, fn, top in (
        (
            24,
            "ocean",
            [c - q, c + q],
            lambda t: abs((t - c) ** 2 - q * q),
            c * c - q * q,
        ),
        (236, "ember", [0.2], lambda t: abs(t - 0.2), exp(-1.2)),
    ):
        axes(
            g,
            x,
            29,
            169,
            74,
            7,
            [(j, str(j)) for j in (0, 2, 4, 6)],
            [(0, "0"), (0.5, ".5"), (1, "1")],
        )
        domain = sorted([*roots, *[j / 36 for j in range(253)]])
        g.append(
            plot(
                [(x + 169 * t / 7, 29 + 74 * exp(-t) * fn(t) / top) for t in domain],
                f"draw={s},line width=1.3pt",
            )
        )
        for r in roots:
            g.append(dot(x + 169 * r / 7, 29, 2.35, s, True))
        g.append(label(x + 169, 20, "$t$"))
    return finish(
        g,
        r"""The upper diagram illustrates the class in Theorem~\ref{stripconstant}.
Only the real part of a root determines strip membership.
The lower curves are the separately normalized limits
$\ee^{-t}|Q_A(t)|/V(A)$ and $\ee^{-t}|Q_B(t)|/V(B)$ in
the extremal example of \cite[Theorem~6.2]{E}. Open circles
mark the three scaled roots. Its background is a single
repeated root, one possible choice in the strip.""",
        "strip",
    )


def parity():
    g = canvas(412, 154)
    g.extend(
        [
            label(0, 146, r"\bfseries A\quad A single right root", "anchor=west"),
            label(217, 146, r"\bfseries B\quad Two growing populations", "anchor=west"),
        ]
    )
    x = 23
    y = 39
    w = 163
    h = 74
    axes(
        g,
        x,
        y,
        w,
        h,
        0.9,
        [(t / 10, str(t / 10).lstrip("0") if t else "0") for t in (0, 3, 6, 9)],
        [(0, "0"), (0.5, ".25"), (1, ".50")],
    )
    for r, style in enumerate(("hot", "other")):
        # Include the exact breakpoints 1-1/j and midpoint ties.
        loc = sorted({0, 0.9, *[1 - 1 / j for j in range(1, 11)]})
        g.append(
            draw(
                [
                    (
                        x + t * w / 0.9,
                        y + h * min(abs(1 - (1 - t) * j) for j in range(r, 15, 2)),
                    )
                    for t in loc
                ],
                style,
            )
        )
    g.append(label(104, 10, r"Population exponent $\alpha$"))
    g.append(
        label(23, 125, r"$\log K_2/\log n$ in the limit", "anchor=west,text=stone")
    )
    g.extend(
        [
            draw([(114, 94), (132, 94)], "hot"),
            label(135, 94, "even $m$", "anchor=west"),
            draw([(114, 108), (132, 108)], "other"),
            label(135, 108, "odd $m$", "anchor=west"),
        ]
    )
    x = 244
    axes(
        g,
        x,
        y,
        w,
        h,
        1.6,
        [(i * 0.4, f"{i * 0.4:.1f}") for i in range(5)],
        [(0, "0"), (0.5, "1/16"), (1, "1/8")],
    )
    a = 1 / 8
    u = 1 / sqrt(6)

    def f(t):
        return a - t * t / 4 if t <= u else (sqrt(t * t + 4 * a) - t) ** 2 / 2

    g.append(
        draw(
            [(x + w * u / 1.6, y), (x + w * u / 1.6, y + 8 * h * f(u))],
            "leader,densely dashed",
        )
    )
    g.append(
        plot(
            [(x + w * t / 1.6, y + 8 * h * f(t)) for t in [j / 100 for j in range(161)]]
        )
    )
    g.append(dot(x + w * u / 1.6, y + 8 * h * f(u), 2.3, "ember", True))
    g.append(
        label(x + w * u / 1.6 + 7, y + 8 * h * f(u) + 8, r"$1/\sqrt6$", "anchor=west")
    )
    g.append(label(x, 125, r"$\log K_2/\log n$ in the limit", "anchor=west,text=stone"))
    g.append(label(325, 10, r"Scaled mismatch $\lambda$"))
    return finish(
        g,
        r"""Limiting powers at two bins. At left, $l=1$ and
$m=n^{\alpha+o(1)}$ grows with the indicated parity.
The right curve is \eqref{phasecurve} with $\alpha=1/2$,
$\beta=1/4$, and odd $l$. Keeping both population powers
fixed still allows different cost powers. The marked
point is the change of formula.""",
        "phase",
    )


def pell():
    g = canvas(412, 171)
    x, y, w, h = 33, 37, 365, 104
    axes(
        g,
        x,
        y,
        w,
        h,
        2,
        [(j / 4, str(j / 4).rstrip("0").rstrip(".")) for j in range(9)],
        [(i / 5, str(i / 5)) for i in range(6)],
    )
    E = 3 + 2 * sqrt(2)

    def f(z):
        return z * z / 32 + max(z * z / 32, 1 / (2 * z))

    for j in range(3):
        pts = []
        for i in range(361):
            v = i / 180
            u = f(2 * E ** (j - v))
            if u <= 1:
                pts.append((x + w * v / 2, y + h * u))
        g.append(plot(pts, "draw=stone!60,line width=.65pt,dashed"))
    g.append(
        plot(
            [
                (
                    x + w * i / 360,
                    y + h * min(f(2 * E ** (j - i / 180)) for j in range(3)),
                )
                for i in range(361)
            ],
            "hot",
        )
    )
    g.append(
        label(x, 158, r"\bfseries The scaled excess above cost one", "anchor=west")
    )
    g.append(label(x + w, 158, r"$\Phi(T)$", "anchor=east,text=ember"))
    g.append(
        label(x + w / 2, 9, r"Phase $\log_E(2T/\epsilon)$, shown over two periods")
    )
    return finish(
        g,
        r"""The envelope in \eqref{period}. The dashed curves
show individual choices of counts. The minimum repeats
after multiplication of $T$ by $3+2\sqrt2$. Each corner
where the winning counts change compares two adjacent
solutions of $u^2-2v^2=-1$.""",
        "pell",
    )


def lines():
    g = canvas(412, 181)
    X = lambda j: 112 + j * 18
    Y = lambda j: 28 + j * 19
    for v in range(0, 7, 2):
        g.append(
            draw(
                [(X(-5.75), Y(v)), (X(5.75), Y(v))],
                "draw=ocean,line width=.85pt" if v == 2 else "guide",
            )
        )
    for i in range(-5, 6, 2):
        g.append(draw([(X(i), Y(0)), (X(i), Y(6))], "guide"))
        for j in range(0, 7, 2):
            g.append(dot(X(i), Y(j), 1.5, "stone!45"))
    g.extend(
        [
            draw([(X(5), Y(6)), (X(-1), Y(0))], "draw=ember,line width=1pt"),
            draw([(X(-1), Y(2)), (X(-5.8), Y(2))], "draw=ocean,->,line width=1.2pt"),
            draw([(X(1), Y(2)), (X(5.8), Y(2))], "draw=ocean,->,line width=1.2pt"),
        ]
    )
    for i, j, s in ((-1, 0, "$-u$"), (1, 0, "$u$"), (3, 0, "$3u$"), (5, 6, "$v$")):
        g.append(dot(X(i), Y(j), 2.5, "ember" if i == 5 else "ink"))
        g.append(label(X(i), Y(j) + (11 if j else -11), s))
    for i in (-1, 1):
        g.append(dot(X(i), Y(2), 3, "ocean", True))
        g.append(
            label(
                X(i) + (15 if i == 1 else -2),
                Y(2) + 11,
                r"$2b" + ("+" if i > 0 else "-") + "u$",
                "text=ocean" + (",anchor=west" if i == 1 else ",anchor=east"),
            )
        )
    g.append(label(0, 173, r"\bfseries A\quad Projected counts", "anchor=west"))
    g.append(draw([(226, 5), (226, 159)], "guide"))
    g.append(label(241, 173, r"\bfseries B\quad Four tests", "anchor=west"))
    for j, (name, sub) in enumerate(
        (
            ("Same counts", "exclude cheaper exchanges"),
            ("Along the line through zero", r"test $3u$ if feasible"),
            ("Left ray", r"start at $2b-u$"),
            ("Right ray", r"start at $2b+u$"),
        )
    ):
        t = 143 - 37 * j
        g.append(label(242, t, str(j + 1), "text=ocean,font=\\bfseries"))
        g.append(label(254, t, name, "anchor=west,font=\\bfseries"))
        g.append(label(254, t - 13, sub, "anchor=west,text=stone"))
    return finish(
        g,
        r"""An improvement at $v=(5,6)$ would force one at
$(v-2u)/3=2b+u$, with $u=(1,0)$ and $b=(0,1)$.
The two arrows cover the entire adjacent line.
The diagram uses the coordinates of the two group counts
after subtracting the complementary counts.""",
        "lines",
    )


def window():
    with (ROOT / "packets" / "reference" / "certified.csv").open() as f:
        case = next(r for r in DictReader(f) if r["case"] == "2-1048576-1024-1-1")
    g = canvas(412, 164)
    a, b = 25, 36
    axes(
        g,
        a,
        b,
        173,
        93,
        6,
        [(i, str(i)) for i in (0, 2, 4, 6)],
        [(0, "0"), (0.5, ".5"), (1, "1")],
    )
    g.append(
        plot(
            [
                (a + 173 * i / 180, b + 93 * (i / 30) ** 2 * exp(2 * (1 - i / 30)))
                for i in range(181)
            ],
            "hot",
        )
    )
    g.append(dot(a + 173 / 6, b + 93, 2.5, "ember", True))
    g.extend(
        [
            label(1, 154, r"\bfseries A\quad Response near purity", "anchor=west"),
            label(110, 8, r"Scaled distance $s=\mu(1-x)$"),
            label(223, 154, r"\bfseries B\quad Sufficient trials", "anchor=west"),
        ]
    )
    rows = [
        ("Separate cycles", int(case["rates_trials_hi"])),
        ("Optimal split", int(case["optimal_trials_hi"])),
        ("Shifted center", 1180484),
        ("Serial approximation", 73780),
    ]
    for e in (4, 9, 14, 19):
        x = 231 + 11 * (e - 4)
        g.append(draw([(x, 27), (x, 137)], "guide"))
        g.append(label(x, 15, rf"$10^{{{e}}}$"))
    for j, (name, val) in enumerate(rows):
        y = 122 - j * 27
        stop = 231 + 11 * (log10(val) - 4)
        g.append(label(231, y + 8, name, "anchor=west"))
        g.append(
            draw(
                [(231, y), (stop, y)],
                "draw=" + ("ember" if j < 2 else "ocean") + ",line width=1.1pt",
            )
        )
        g.append(dot(stop, y, 2.0, "ember" if j < 2 else "ocean", j > 1))
    return finish(
        g,
        r"""A window for eigenvalues just below one.
The top two rows on the logarithmic trial axis use a
fixed polynomial. The bottom two change the polynomial
while retaining the target and tolerance. These are
sufficient ideal budgets, with the upper endpoint plotted
for the separate cycles.""",
        "window",
    )


if __name__ == "__main__":
    print("\n\n".join(f() for f in (strip, parity, pell, lines, window)))
