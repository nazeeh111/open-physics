"""Generate the exact rectangle map from a prepared table calculation.

The labels are zero-based addresses. Each panel has its own linear scales.
Coordinates in the SVG are decimal rationals with no rounding.
"""
from fractions import Fraction
from pathlib import Path
import argparse
import sys
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import matrix_table
from record_replay import require

MAP = HERE.parent/"six-regions.svg"
ROWS = {1272: "U01_0001", 1282: "U01_0011", 1273: "U01_0002",
        1297: "U01_0026", 1298: "U01_0027", 72: "B01_0073"}
COLORS = {1272: ("#f7d698", "#805117"), 1273: ("#b2dece", "#16624c"),
          1282: ("#cae0ea", "#205474"), 1297: ("#b2dece", "#16624c"),
          1298: ("#70b9b2", "#154f50"), 72: ("#f3c3a7", "#8e4021")}


def decimal(q):
    q = Fraction(q)*100000
    require(q.denominator == 1 and q >= 0, "exact coordinates")
    n, r = divmod(q.numerator, 100000)
    return f"{n}.{r:05}".rstrip("0").rstrip(".")


def scales(i):
    return ((626, 26000000, 42000, 27400000, 24000) if i == 72
            else (82, 0, 5000, 24000000, 1800))


def project(i, box):
    x, x0, sx, z0, sz = scales(i)
    a, b, c, d = box
    return [x+Fraction((a-x0)*sx, 10**8), 372-Fraction((d-z0)*sz, 10**8),
            Fraction((b-a)*sx, 10**8), Fraction((d-c)*sz, 10**8)]


def draw(rows):
    lines = ['<svg xmlns="http://www.w3.org/2000/svg" width="1024" height="458" '
             'viewBox="0 0 1024 458" role="img" aria-labelledby="title desc">',
             '  <title id="title">Six closed rectangles checked in Lean</title>',
             '  <desc id="desc">Each panel plots the smaller absolute qubit mean x against '
             'the larger absolute mean z. Five regions are near the vertical axis. '
             'A separate region near (0.265, 0.28) uses enlarged scales.</desc>',
             '  <rect width="1024" height="458" fill="white"/>',
             '  <g font-family="Arial, Helvetica, sans-serif" font-size="16" fill="#173447">']

    def text(x, y, label, anchor="middle", style=""):
        attr = " "+style if style else ""
        lines.append(f'    <text x="{x}" y="{y}" text-anchor="{anchor}"{attr}>{label}</text>')

    def path(d, style):
        lines.append(f'    <path d="{d}" {style} fill="none"/>')

    dark = 'stroke="#18394d" stroke-width="1.5"'
    pale = 'stroke="#c6d2d6" stroke-width="1" stroke-dasharray="3 4"'
    strong = 'font-weight="bold"'
    for right in (False, True):
        start, end = ((626, 962) if right else (82, 482))
        xlabels = (["0.260", "0.262", "0.264", "0.266", "0.268"] if right
                   else ["0", "0.02", "0.04", "0.06", "0.08"])
        zlabels = (["0.274", "0.277", "0.280", "0.283", "0.286"] if right
                   else ["0.25", "0.30", "0.35", "0.40"])
        text(start, 31, "B   Enlarged view" if right else "A   Near a fair readout",
             "start", 'font-size="20" '+strong)
        text(start-34, 62, "z", "middle", 'font-size="19" font-family="Georgia,serif" font-style="italic"')
        for j, label in enumerate(xlabels):
            x = start+j*(end-start)//4
            path(f"M{x} 70V372", pale)
            path(f"M{x} 372v6", dark)
            text(x, 398, label)
        for j, label in enumerate(zlabels):
            y = 372-72*j if right else 354-90*j
            path(f"M{start} {y}H{end}", pale)
            path(f"M{start-6} {y}h6", dark)
            text(start-12, y+5, label, "end")
        text((start+end)//2, 434, "Smaller absolute mean x")
    centers = {}
    for i, tag in ROWS.items():
        name, data = rows[i]
        require(name == "r"+tag, tag)
        a, b, c, d = project(i, data["box"])
        x, y, w, h = map(decimal, [a, b, c, d])
        centers[i] = (decimal(a+c/2), decimal(b+d/2+5))
        fill, color = COLORS[i]
        lines.append(f'    <rect id="row{i}" x="{x}" y="{y}" width="{w}" height="{h}" '
                     f'fill="{fill}" stroke="{color}" stroke-width="1.8"/>')
    for start, end in ((82, 482), (626, 962)):
        path(f"M{start} 69V372H{end+5}", dark)
    for i, (x, y) in centers.items():
        if i != 1272:
            text(x, y, str(i), "middle", strong)
    path("M107 141.25v22h28", dark)
    text(141, 169, "1272", "start", strong)
    path("M529 16V440", 'stroke="#d4dfe4"')
    lines.extend(["  </g>", "</svg>"])
    return "\n".join(lines)+"\n"


def validate(rows, svg):
    # Invert each transform using only the serialized numbers.
    nodes = {r.get("id"): r for r in ET.fromstring(svg).iter() if r.get("id", "").startswith("row")}
    require(len(nodes) == 6, "row count")
    for i in ROWS:
        node = nodes[f"row{i}"]
        x, y, w, h = [Fraction(node.get(k)) for k in ["x", "y", "width", "height"]]
        ox, x0, sx, z0, sz = scales(i)
        actual = [x0+(x-ox)*10**8/sx, x0+(x+w-ox)*10**8/sx,
                  z0+(372-y-h)*10**8/sz, z0+(372-y)*10**8/sz]
        require(actual == rows[i][1]["box"], f"endpoint mismatch at {i}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="prepared bounded_replay.py directory")
    p.add_argument("--write", type=Path, help="write a new SVG instead of comparing")
    opt = p.parse_args()
    rows = matrix_table.load(opt.directory/"plans", opt.directory/"CQC")
    svg = draw(rows)
    validate(rows, svg)
    if opt.write:
        with opt.write.open("x", encoding="utf8") as stream:
            stream.write(svg)
    else:
        require(MAP.read_bytes() == svg.encode(), "illustration changed")
    print("All 24 plotted endpoints agree with the matrix archive.")


if __name__ == "__main__":
    main()
