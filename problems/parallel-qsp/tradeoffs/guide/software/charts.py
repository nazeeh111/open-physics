"""Regenerate the article's vector illustrations from the formulas and checked examples.

Run without options to check the saved plot coordinates. Lines join the
displayed samples. Analytic bounds and certificates are separate from the plots.
"""

import csv
import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import log10, sqrt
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


def assignments():
    a = read("opposite.proof.json")
    if a["input"] != {"k": 4, "q": 12, "sites": [[0, 0, 44], [-1, 0, 2], [1, 0, 2]]}:
        raise ValueError("figure input")
    s = style
    w, H = 6.25, 2.08
    for side, mode in enumerate(["continue", "restart"]):
        dx = 0.54 + side * 7.62
        data = a["allocations"][mode]
        title = ["Continue the cycle", "Restart at slot one"][side]
        s += node(dx + w / 2, 4.84, title, "qink,font=\\small\\bfseries")
        for j, (blank, minus, plus) in enumerate(data["rows"]):
            kinds = [0] * blank + [-1] * minus + [1] * plus
            if len(kinds) != 12:
                raise ValueError("row")
            y = 4.315 - 0.335 * j
            s += node(dx + 0.045, y, "$" + str(j + 1) + "$", "qteal" if j < 2 else "qred")
            for t, m in enumerate(kinds):
                x = dx + 0.48 + t * 0.505
                if m == 0:
                    s += rf"\fill[qgray!62] ({x:.4f},{y:.4f}) circle (1.6pt);" + "\n"
                elif m == -1:
                    s += (
                        rf"\fill[qink] ({x - 0.083:.4f},{y - 0.083:.4f}) rectangle ++(.166,.166);"
                        + "\n"
                    )
                else:
                    s += (
                        rf"\draw[qink,line width=.8pt] ({x:.4f},{y:.4f}) circle (2.55pt);"
                        + "\n"
                    )
        s += axes(dx, w, H, [(0, "$-1$"), (0.5, "$0$"), (1, "$1$")], [(0, "$0$"), (1, "$1$")])
        for j in [2, 0]:
            a0, b, c = data["rows"][j]
            norm = 2 if a0 == 11 else 5**5 / 6**6 if a0 == 10 else 1
            X = sorted(set([-1 + i / 120 for i in range(241)] + [-sqrt(5 / 6), sqrt(5 / 6)]))
            pts = [
                (dx + (1 + x) * w / 2, H * abs(x) ** a0 * (1 + x) ** b * (1 - x) ** c / norm)
                for x in X
            ]
            s += line(pts, "qsecond" if j else "qfirst")
        s += node(
            dx + w / 2,
            -0.83,
            [r"$A\approx 244\,152\,755$", r"$A\approx 19.20$"][side],
            "qink",
        )
    s += r"""
\draw[qfirst] (2.61,2.70)--(3.20,2.70);
\node[right] at (3.27,2.70) {Slots $1,2$};
\draw[qsecond] (8.96,2.70)--(9.55,2.70);
\node[right] at (9.62,2.70) {Slots $3,4$};
"""
    M = Q(11, 12) ** 22 / 144
    m = Q(5**5, 6**6)
    for tag, cost in [("continue", 256 / M**2), ("restart", m**4 / M**2)]:
        left, right = a["allocations"][tag]["squared"]
        if not left <= 2 ** a["bits"] * cost <= right:
            raise ValueError("assignment cost")
    if not 12700000 < 256 / m**4 < 12800000:
        raise ValueError("ratio")
    return centered(s)


def centered(s):
    return r"\par{\centering" + "\n" + s + end + r"\par}" + "\n"


def widths():
    s = style
    for x, t in [
        (0.6, "Slots"),
        (2.1, "Cap"),
        (7.45, "Root assignment"),
        (13.7, r"Minimum $A$"),
    ]:
        s += node(x, 3.17, t, r"font=\small\bfseries,qink")
    s += line([(0, 2.87), (14.6, 2.87)], "qaxis")
    cases = [
        (6, [6, 6], "1"),
        (3, [3] * 4, "73.72"),
        (5, [5, 5, 1, 1], "4.19"),
        (1, [1] * 12, r"1\,296"),
    ]
    for i, (q, sizes, n) in enumerate(cases):
        k = len(sizes)
        y = 2.43 - 0.646 * i
        if sum(sizes) != 12 or max(sizes) > q:
            raise ValueError("size")
        count = sum(sizes[2:])
        if count != max(0, 12 - 2 * q):
            raise ValueError("wrong exponent")
        A = Q(6) ** (2 * count)
        val = Q(n.replace(r"\,", ""))
        if not (val - Q(1, 200)) ** 5 <= A < (val + Q(1, 200)) ** 5:
            raise ValueError((n, float(A) ** 0.2))
        s += node(0.6, y, "$" + str(k) + "$", "font=\\small,qink")
        s += node(2.1, y, "$" + str(q) + "$", "font=\\small,qink")
        s += node(14.39, y, "$" + n + "$", r"left,font=\small\bfseries,qink")
        j = 0
        for h, size in enumerate(sizes):
            for item in range(size):
                x = 3.43 + 0.741 * j
                j += 1
                if h < 2 and item == 0:
                    s += (
                        rf"\fill[qink] ({x - 0.096:.4f},{y - 0.096:.4f}) rectangle ++(.192,.192);"
                        + "\n"
                    )
                else:
                    s += rf"\fill[qteal] ({x:.4f},{y:.4f}) circle (2.55pt);" + "\n"
            if j < 12:
                s += line([(x + 0.3705, y - 0.218), (x + 0.3705, y + 0.218)], "qaxis")
    return centered(s)


def powers():
    s = style
    for i, k in enumerate(range(2, 9)):
        h = Q(k * k // 4, k)
        if h < Q(2 * k, 9):
            raise ValueError("lower exponent")
        x = 2.13 + 1.84 * i
        s += line([(x, 0.15), (x, 0.15 + 0.46 * float(h))], r"draw=qteal,line width=3pt")
        s += node(x, 0.42 + 0.46 * float(h), "$" + str(h) + "$", "qink")
        s += node(x, -0.169, "$" + str(k) + "$", "qink")
    s += node(0.2, -0.169, r"Slots $k$", "right,qink")
    s += node(0.2, 0.737, r"$h_k$", "right,qink")
    s += line([(1.64, 0.116), (13.76, 0.116)], "qaxis")
    return centered(s)


def rows(file):
    with (HERE / "cases" / file).open("r", encoding="utf8", newline="") as stream:
        return list(csv.DictReader(stream))


def filtering():
    s = style
    data = [row for row in rows("study.csv") if row["m"] == "120"]
    labels = [
        ("1.380696", "1.380697"),
        ("1.201571", "1.201692"),
        ("1.061755", "1.063272"),
        ("0.999999", "1.000381"),
    ]

    def horizontal(x):
        return 2.6 + 17.6 * (x - 1)

    for u, label in [(1, "1"), (1.1, "1.1"), (1.2, "1.2"), (1.3, "1.3"), (1.4, "1.4")]:
        x = horizontal(u)
        s += line([(x, 0.12), (x, 2.5)], "qguide")
        s += node(x, -0.164, "$" + label + "$", "qink")
    x = horizontal(1.01)
    s += line([(x, 0.12), (x, 2.56)], r"qsecond")
    s += node(x, 2.79, r"limit $1.01$", "qred")
    s += node(12.61, 2.79, r"Certified interval", "qink")
    for i, (a, b) in enumerate(labels):
        row = next(r for r in data if int(r["k"]) == 40 + i)
        lo = Q(row["lower"])
        hi = Q(row["achieved_high"])
        if not Q(a) <= lo <= hi <= Q(b):
            raise ValueError(row)
        if not (lo > Q(101, 100) if i < 3 else hi <= Q(101, 100)):
            raise ValueError("wrong threshold")
        y = 2.224 - 0.632 * i
        s += node(0.17, y, str(i + 40) + " slots", "right,qink")
        s += line([(horizontal(1), y), (horizontal(float(hi)), y)], "qaxis")
        x = horizontal(float(hi + lo) / 2)
        color = "qteal" if i == 3 else "qink"
        s += rf"\fill[{color}] ({x:.5f},{y}) circle (2.6pt);" + "\n"
        s += node(12.61, y, "$[" + a + r",\," + b + "]$", color)
    return centered(s)


def budget():
    s = style
    data = [row for row in rows("budgets.csv") if row["case"] == "edge-2-4"]

    def horizontal(x):
        return 3.525 + 2.04 * (x - 4)

    for e in range(4, 8):
        x = horizontal(e)
        s += line([(x, 0.1), (x, 2.44)], "qguide")
        s += node(x, -0.169, "$10^" + str(e) + "$", "qink")
    s += node(11.08, 2.747, "Range only", "qred")
    s += node(13.59, 2.747, "Second moment", "qteal")
    for i, (name, title) in enumerate(
        [("exact", "Direct"), ("carrier", "Perturbed"), ("effects", "All outcomes")]
    ):
        r = next(row for row in data if row["method"] == name)
        n, m = int(r["range_shots"]), int(r["shots"])
        if (
            int(r["depth"]) != 8
            or (n, m) != [(7753622, 302535), (51914, 35630), (11852, 11852)][i]
        ):
            raise ValueError(r)
        y = 2.058 - 0.802 * i
        s += node(0.08, y, title, "right,qink")
        for j, (val, te) in enumerate([(n, 11.08), (m, 13.59)]):
            color = "qteal" if j else "qred"
            py = y + (0.12 if not j else -0.12)
            x = horizontal(log10(val))
            s += line([(horizontal(4), py), (x, py)], "draw=" + color + ",line width=1.15pt")
            if j:
                s += rf"\fill[{color}] ({x:.5f},{py}) circle (2.17pt);" + "\n"
            else:
                s += (
                    rf"\fill[{color}] ({x - 0.077:.5f},{py - 0.077}) rectangle ++(.154,.154);"
                    + "\n"
                )
            label = f"{val:,}".replace(",", r"\,")
            s += node(te, y, "$" + label + "$", color)
    return centered(s)


if __name__ == "__main__":
    write(
        {
            "slots": assignments(),
            "widths": widths(),
            "powers": powers(),
            "filter": filtering(),
            "budget": budget(),
        }
    )
