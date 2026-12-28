"""Check the plotted numbers and the rectangle outlines against independent data.

The paper's verifier certifies the bounds. This script checks that the
journal figures and the short guide represent the same calculations.
Run with Python 3.10 or later. Only the standard library is needed.
"""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from pathlib import Path
import gzip
import json
import re

HERE = Path(__file__).resolve().parents[1]
PAPER = HERE.parents[1] / "paper"
UNIT = 100_000_000


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def points(text):
    return [(D(x), D(z)) for x, z in re.findall(r"\(([\d.]+),([\d.]+)\)", text)]


def scaled(value):
    exact = value * UNIT
    require(exact == int(exact), "nonintegral endpoint")
    return int(exact)


def log2(x):
    return x.ln() / D(2).ln()


def entropy(law):
    require(sum(law) == 1 and min(law) >= 0, "probability law")
    masses = (D(p.numerator) / p.denominator for p in law if p)
    return -sum(p * log2(p) for p in masses)


def measurement(table):
    marginal_a = [sum(row) for row in table]
    marginal_b = [sum(col) for col in zip(*table)]
    return entropy(marginal_a) + entropy(marginal_b) - entropy(sum(table, []))


def tables_and_curve(source, guide):
    values = re.findall(
        r"\\node\[text=(?:figink|white)\] at \(([012]),([01])\) \{\$([\d/]+)\$\};",
        source)
    require(len(values) == 12, "expected two 2 by 3 tables")
    tables = []
    for start in [0, 6]:
        observed = {(1-int(y), int(x)): F(v) for x, y, v in values[start:start+6]}
        expected = {}
        for i, sign in enumerate([1, -1]):
            for j, cosine in enumerate([1, F(-1, 2), F(-1, 2)]):
                expected[i, j] = (F(i == j, 2) if start == 0
                                  else (1 + sign * cosine / F(2)) / 6)
        require(observed == expected, "probability grid")
        tables.append(observed)

    def to_rows(t):
        return [[t[i, j] for j in range(3)] for i in range(2)]

    iq, ir = map(measurement, map(to_rows, tables))
    quantum = 2 - entropy([F(3, 4), F(1, 4), 0, 0, 0, 0])
    gap = quantum - iq - ir
    require(abs(gap * 12 - log2(D(6912)/3125)) < D("1e-45"), "logarithmic identity")
    if guide:
        require(f"({1/quantum:.8f},13)".replace("(0.", "(.") in source, "first bar length")
        require(f"({(iq+ir)/quantum:.8f},13)".replace("(0.", "(.") in source, "second bar length")
        for amount in [quantum, ir, gap]:
            require(f"{amount:.5f}" in source, "bar annotation")

    # The plotted ordinates come from the entropies of the two spectra.
    # The check below instead evaluates the information of all six cells.
    curve = points(source.split("plot coordinates {", 1)[1].split("};", 1)[0])
    parameters = ([D(i)/80 for i in range(80)] +
                  [1 - 1/D(160*2**j) for j in range(10)] + [D(1)])
    require(len(curve) == len(parameters), "plot sample count")
    for s, (abscissa, ordinate) in zip(parameters, curve, strict=True):
        t = F(s)
        eigs = [(1+t)/2, (1-t)/2]
        table = [[(1 + sign*t*c)/6 for c in (1, F(-1, 2), F(-1, 2))]
                 for sign in (1, -1)]
        direct = 2 - entropy(eigs) - iq - measurement(table)
        require(abs(s-abscissa) <= D("5.01e-9"), ("abscissa", s))
        require(abs(direct-ordinate) <= D("5.01e-9"), ("ordinate", s))
    marker = "(.5," + f"{gap:.8f}"[1:] + ")"
    require(marker in source, "marked point")
    require(f"{curve[-1][1]:.5f}" in source, "endpoint label")
    print("Matched both probability tables, the strict gap and all", len(curve), "plotted points.")


def get_boxes():
    boxes = []
    for file in sorted((HERE / "tiles").glob("*.gz")):
        with gzip.open(file, "rt", encoding="ascii") as data:
            rows = json.load(data)["rectangles"]
        for number, (bounds, *_) in enumerate(rows, 1):
            boxes.append((*bounds, file.stem[0], file.stem, number))
    require(Counter(b[4] for b in boxes) == {"B": 992, "T": 280, "U": 481}, "box counts")
    return boxes


def spans(shape, twice_z):
    """Intersect the polygon with the interior of a horizontal slab."""
    xs = []
    for (x, z), (u, v) in zip(shape, shape[1:]+shape[:1]):
        require(x == u or z == v, "not a rectilinear staircase")
        if 2*min(z, v) < twice_z < 2*max(z, v):
            xs.append(x)
    xs.sort()
    require(len(xs) % 2 == 0, "odd crossing count")
    return list(zip(xs[::2], xs[1::2]))


def sector(source, boxes):
    legends = {"bounded": "B", "scaled": "U", "tail": "T"}
    shapes = []
    for name, raw in re.findall(r"\\fill\[(bounded|scaled|tail)\] ([^;]+);", source):
        points_in_shape = [(scaled(x), scaled(z)) for x, z in points(raw)]
        shapes.append((legends[name], points_in_shape))
    require(Counter(n for n, _ in shapes) == {"B": 1, "U": 1, "T": 2}, "map shapes")
    bottom, top = 20_000_000, 99_950_000
    cuts = {bottom, top}
    for _, _, z, t, *_ in boxes:
        cuts.update(i for i in [z, t] if bottom <= i <= top)
    require(len(cuts) == 251, "slabs")
    for _, poly in shapes:
        require(all(z in cuts for _, z in poly), "outline height")
    runs = 0
    for a, b in zip(sorted(cuts), sorted(cuts)[1:]):
        active = [(l, r, name) for l, r, z, t, name, *_ in boxes if z <= a and b <= t]
        paint = [(l, r, name) for name, poly in shapes for l, r in spans(poly, a+b)]
        endpoints = sorted({0, b} | {x for l, r, _ in active+paint for x in [l, r]})
        for l, r in zip(endpoints, endpoints[1:]):
            if l >= b or l*l+a*a >= UNIT*UNIT:
                continue
            available = {n for lo, hi, n in active if lo <= l and r <= hi}
            colors = [n for lo, hi, n in paint if lo <= l and r <= hi]
            require((colors and colors[-1] in available) or (not colors and not available),
                    ("map", a, b, l, r, available, colors))
            runs += 1
    print("Checked the colored regions on", runs, "intervals in all 250 slabs.")


def strip(source, boxes):
    a, b = 92_000_000, 92_208_000
    cells = sorted((l, r, file) for l, r, lo, hi, _, file, _ in boxes if lo <= a and b <= hi)
    require(len(cells) == 13 and {file for _, _, file in cells} == {"T02"}, "enlargement")
    require(cells[0][0] == 0 and cells[-1][1] == 27_298_000, "slab extent")
    require(all(x[1] == y[0] for x, y in zip(cells, cells[1:])), "interval chain")
    txt = source.split(r"\fill[tail!73]", 1)[1].split(r"\end{tikzpicture}", 1)[0]
    cuts = txt.split(r"\foreach \x in {", 1)[1].split("}", 1)[0]
    require([scaled(D(v.strip())) for v in cuts.split(",")] == [r for _, r, _ in cells[:-1]],
            "vertical cuts")
    arc = points(txt.split(r"\fill[plane]", 1)[1].split(";", 1)[0])[1:-1]
    require(len(arc) == 21, "arc sample count")
    for k, (x, y) in enumerate(arc):
        z = (a+y*(b-a))/UNIT
        require(y == D(k)/20 and abs(x-(1-z*z).sqrt()) < D("5.01e-9"), "arc point")
    print("Checked all 13 intervals in the enlargement and the unit-circle boundary.")


def main():
    boxes = get_boxes()
    with localcontext() as ctx:
        ctx.prec = 55
        for file in ["cover.tex", "reader.tex"]:
            print(file)
            src = (PAPER/file).read_text()
            tables_and_curve(src, file == "reader.tex")
            sector(src, boxes)
            if file == "cover.tex":
                strip(src, boxes)


if __name__ == "__main__":
    main()
