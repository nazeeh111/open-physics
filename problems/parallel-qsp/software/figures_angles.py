"""Generate the diagrams and the curves used in angles.tex."""

from math import cos, cosh, pi, sin, sinh


def picture(lines, label, caption):
    return "\n".join(
        [
            r"\begin{figure}[tb]",
            r"\centering",
            r"\begin{tikzpicture}[x=1pt,y=1pt,font=\small,text=ink,line cap=round,line join=round]",
            *lines,
            r"\end{tikzpicture}",
            r"\caption{" + caption + r"}\label{fig:" + label + "}",
            r"\end{figure}",
        ]
    )


def lab(x, y, txt, options=""):
    return rf"\node[{options}] at ({x:.2f},{y:.2f}) " + "{" + txt + "};"


def line(coords, style="guide"):
    return (
        r"\draw["
        + style
        + "] "
        + " -- ".join(f"({x:.2f},{y:.2f})" for x, y in coords)
        + ";"
    )


def dot(x, y, r=2, color="ocean"):
    return rf"\fill[{color}] ({x:.2f},{y:.2f}) circle ({r:.2f}pt);"


def curve(x, y, dx, dy, f, color, m=120):
    xy = [(x + dx * j / m, y + dy * f(j / m)) for j in range(m + 1)]
    return (
        r"\draw["
        + color
        + r"] plot coordinates {"
        + (
            "\n".join(
                "".join(f"({a:.2f},{b:.2f})" for a, b in xy[k : k + 5])
                for k in range(0, len(xy), 5)
            )
        )
        + "};"
    )


def lower():
    lines = []
    for a, title in [(24, "Full product"), (236, "Two factors")]:
        lines += [lab(a - 8, 150, r"\textbf{" + title + "}", "anchor=west")]
        for t in range(4):
            lines += [
                lab(a - 6, 22 + 33 * t, str(t), r"anchor=east,font=\footnotesize"),
                line([(a, 22 + 33 * t), (a + 167, 22 + 33 * t)]),
            ]
        for t in [0, 0.5, 1]:
            lines.append(
                lab(
                    a + 167 * t,
                    10,
                    "$" + str(int(2 * t - 1)) + "$",
                    r"font=\footnotesize",
                )
            )
    b = 10 ** (1 / 9)

    def z(t):
        return abs((1 + b) * t - b)

    for x, f, style in [
        (24, lambda t: t * z(t) ** 9, "draw=ink,line width=1.4pt"),
        (236, lambda t: t * z(t) ** 4, "draw=ocean,line width=1.45pt"),
        (
            236,
            lambda t: z(t) ** 5,
            "draw=ember,line width=1.35pt,dash pattern=on 4pt off 2pt",
        ),
    ]:
        lines.append(curve(x, 22, 167, 33, f, style))
    lines += [
        dot(191, 55, 2.3, "ink"),
        lab(147, 67, r"$\|P\|=1$"),
        dot(236, 22 + 33 * b**5, 2.5, "ember"),
        lab(247, 133, r"$\|G\|\simeq3.59$", "anchor=west,text=ember"),
        lab(354, 67, r"$\|F\|=1$", "text=ocean"),
        dot(403, 55, 2.3),
        lab(88, 112, r"$P=t z^9$", "fill=white"),
        lab(88, 94, r"$t=(1+x)/2$"),
        lab(88, 77, r"$z=(1+b)t-b$"),
    ]
    return picture(
        lines,
        "split",
        r"""One exceptional root forces a loss. Take $b=10^{1/9}$.
The full product has its largest magnitude at $x=1$.
The only balanced split up to order gives $F=t z^4$
and $G=z^5$. The dashed factor peaks at $x=-1$.
All curves show absolute values on the same scale.""",
    )


def shapes():
    lines = []
    for i, (title, interval, act) in enumerate(
        [
            ("Whole line", (-1, 1), "Smooth both sides"),
            ("Right ray", (0, 1), "Correct the edge"),
            ("Left ray", (-1, 0), "Correct the edge"),
            ("Point", (0, 0), "Use the mass ratio"),
        ]
    ):
        a = 52 + 104 * i
        lines += [
            lab(a, 100, r"\textbf{" + title + "}", r"font=\footnotesize"),
            line([(a - 41, 43), (a + 41, 43)]),
            line([(a, 38), (a, 82)]),
            lab(a, 31, "$0$", r"font=\footnotesize"),
        ]
        l, h = interval
        if l < h:
            lines.append(
                line([(a + 41 * l, 43), (a + 41 * h, 43)], "draw=ocean,line width=3pt")
            )
        lines.append(dot(a, 43, 2.8))
        if l == 0:
            lines.append(line([(a, 43), (a - 41, 78)], "draw=ember,line width=1.3pt"))
        if h == 0:
            lines.append(line([(a, 43), (a + 41, 78)], "draw=ember,line width=1.3pt"))
        lines.append(lab(a, 11, act, r"font=\footnotesize,text=stone"))
    return picture(
        lines,
        "shapes",
        r"""What the proof sees after rescaling around a test.
Blue marks the zero set of the limiting clearance.
The rising sides indicate positive values schematically.
The compactness argument classifies the zero sets only.
Other shapes can occur at exceptional scales.""",
    )


def lever():
    lines = [
        line([(17, 39), (137, 39)]),
        line([(278, 39), (398, 39)]),
        line([(137, 39), (278, 39)], "draw=stone,densely dotted,line width=.8pt"),
        lab(207, 105, r"\textbf{Three positions, one transfer}"),
        lab(207, 77, r"$p=\lambda a+(1-\lambda)b'$"),
        lab(65, 58, "$t$"),
        dot(65, 39, 3, "ink"),
        lab(137, 57, "$a$"),
        lab(208, 57, "$p$"),
        lab(278, 57, "$b'$"),
        dot(137, 39, 3.7),
        dot(278, 39, 3.7),
        dot(208, 39, 4.1, "ember"),
        lab(137, 21, r"$-2\lambda$", "text=ocean"),
        lab(208, 21, "$+2$", "text=ember"),
        lab(278, 21, r"$-2(1-\lambda)$", "text=ocean"),
        line([(127, 6), (288, 6)]),
        lab(17, 77, "test outside", r"font=\footnotesize,anchor=west,text=stone"),
        lab(398, 77, "total zero", r"font=\footnotesize,anchor=east,text=stone"),
    ]
    return picture(
        lines,
        "transfer",
        r"""Before integer rounding, a centered transfer has
zero total and zero first moment. Its log contribution at an exterior
test $t$ is positive by concavity of $\log|t-v|$ in the position $v$.
Changing the overall sign reverses that contribution.
This is the sign used to reduce a large accumulated error.""",
    )


def children():
    count = 11
    st = 0
    flags = [0]
    for i in range(1, count):
        f = int(st <= 0)
        st += count * f - i
        flags.append(f)
    flags.append(1)
    lines = [
        lab(14, 137, r"\textbf{One parent with total $+2$}", "anchor=west"),
        lab(405, 137, r"$11$ children", "anchor=east,text=stone"),
        dot(210, 110, 3.5, "ink"),
    ]
    for i in range(count):
        x = 25 + 37 * i
        v = flags[i + 1] - flags[i]
        col = "ocean" if v == 1 else "ember" if v < 0 else "stone"
        lines += [
            line([(210, 110), (x, 77)]),
            dot(x, 77, 3.4, col),
            lab(
                x,
                61,
                "$" + ("+2" if v > 0 else "-2" if v < 0 else "0") + "$",
                "text=" + col,
            ),
        ]
    lines += [
        line([(16, 44), (405, 44)]),
        lab(
            14,
            31,
            "Total assigned to the first $i$ children",
            r"anchor=west,font=\footnotesize",
        ),
        lab(405, 31, "$2F_i$", r"anchor=east,font=\footnotesize"),
    ]
    for i, v in enumerate(flags[1:]):
        lines.append(lab(25 + i * 37, 12, str(v * 2), r"font=\footnotesize"))
    return picture(
        lines,
        "integer",
        r"""Spreading a signed count without splitting any root.
At step $i$ the choice of $F_i$ keeps the running sum of
$F_i-i/11$ within one of zero. The child values can be negative.
Their sum is exactly two.""",
    )


def ellipse():
    lines = []
    for w, col in [
        (0.14, "draw=ocean,line width=1.4pt"),
        (0.07, "draw=stone,dashed,line width=.85pt"),
    ]:
        coords = [
            (
                209 + 161 * cos(pi * t / 60) * cosh(pi * w),
                90 - 161 * sin(pi * t / 60) * sinh(pi * w),
            )
            for t in range(121)
        ]
        lines.append(line(coords, col))
    lines += [
        line([(17, 90), (402, 90)]),
        line([(209, 12), (209, 168)]),
        line([(48, 90), (370, 90)], "draw=ink,line width=1.5pt"),
    ]
    for a in [0, 0.22, 0.5, 0.78, 1]:
        x, y = (
            209 + 161 * cos(pi * a) * cosh(pi * 0.14),
            90 - 161 * sin(pi * a) * sinh(pi * 0.14),
        )
        lines += [dot(x, y, 3, "ember"), dot(x, 180 - y, 3, "ember")]
    for x, t in [(48, "$-1$"), (209, "$0$"), (370, "$1$")]:
        lines += [lab(x, 101, t, "fill=white,inner sep=1pt")]
    lines += [
        lab(209, 183, r"$\cos(\pi(a+\mathrm i b))$ and its conjugate"),
        lab(
            209,
            3,
            "greatest vertical displacement",
            r"font=\footnotesize,fill=white,inner sep=1pt",
        ),
        lab(136, 70, "$b=0.07$", r"text=stone,font=\footnotesize"),
        lab(333, 28, "$b=0.14$", r"text=ocean,font=\footnotesize"),
    ]
    return picture(
        lines,
        "angles",
        r"""A bound on angular height confines the roots to
a filled ellipse. Two heights are exaggerated for visibility.
At the middle of the interval a small height $b$ gives a
displacement of order $b$. At the tips it gives a displacement
of order $b^2$.""",
    )


def reversal():
    lines = []
    for j, (title, unit, labels) in enumerate(
        [
            ("Slope magnitude", "in units of $1/4194304$", ("28 671", "28 673")),
            (
                "Cost above one",
                "in units of $10^{-12}$, rounded",
                ("10 709 653", "10 703 665"),
            ),
        ]
    ):
        x = 10 + 210 * j
        lines += [
            lab(x, 122, r"\textbf{" + title + "}", "anchor=west"),
            lab(x, 105, unit, r"anchor=west,font=\footnotesize,text=stone"),
        ]
        for i, (name, col) in enumerate([("A", "ember"), ("B", "ocean")]):
            y = 75 - 41 * i
            z = x + (48 if i == j else 160)
            lines += [
                lab(x + 6, y, "$" + name + "$", "text=" + col),
                line([(x + 25, y), (x + 187, y)]),
                dot(z, y, 3.4, col),
                lab(
                    z,
                    y - 14,
                    labels[i].replace(" ", r"\,"),
                    r"font=\footnotesize,text=" + col,
                ),
            ]
    lines += [line([(210, 5), (210, 126)])]
    return picture(
        lines,
        "reversal",
        r"""The smaller value is on the left in each panel,
on separate magnified scales. In the perturbed eight-root example,
$A$ is the unique slope winner up to order. The cheaper factorization
is $B$. Section~\ref{sec:solver} gives certified brackets.""",
    )


def figures():
    return {
        "LOWER": lower(),
        ("limits-b", r"\begin{lemma}\label{typical}"): shapes(),
        ("feedback-b", r"\paragraph{Sign and size.}"): lever(),
        ("units-b", "To propagate a unit down the tree,"): children(),
        ("band-b", r"\subsection{The unsigned probe}"): ellipse(),
        ("slope-b", "For either positive-slope row"): reversal(),
    }


if __name__ == "__main__":
    print("\n\n".join(figures().values()))
