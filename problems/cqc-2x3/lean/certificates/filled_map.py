"""Recreate the picture and check the region on an exact cell decomposition.

All geometric comparisons use the integer units of the Lean records.
Only positioning text and drawing the small locator use floating point.
"""
from pathlib import Path
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape
import argparse
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import matrix_table
import combined_map as previous

ADD = frozenset(range(1292, 1297))
DONE = previous.DONE | ADD
from record_replay import require

MAP = HERE.parent/"filled-regions.svg"
OUTSIDE = {72, 1023}
REGIONS = [
    (0, 16_000_000, 25_000_000, 26_250_000),
    (0, 8_000_000, 25_000_000, 40_000_000),
    (26_218_159, 26_615_565, 27_666_666, 28_333_333),
    (0, 3_642_342, 92_810_368, 93_184_229),
]
SCALE = 100_000_000


def inputs(rows):
    data = previous.inputs(rows)
    source = (HERE/"CQC/FilledGeometry.lean").read_text()
    intro = source.split("def selected : Finset Address :=", 1)[1].split("theorem count", 1)[0]
    chosen = list(map(int, re.findall(r"insert (\d+)", intro)))
    require(chosen == sorted(ADD) and "Combined.selected" in intro, "extended selection")
    matches = re.findall(r"have \w : Band (\d+) (\d+) (\d+) (\d+) :=\s+"
                         r"Band.of_row (\d+) ", source)
    extra = {int(i): tuple(map(int, v)) for *v, i in matches}
    require(len(matches) == 5 and not data.keys() & extra.keys(), "five additional rows")
    require(extra == {i: tuple(rows[i][1]["box"]) for i in ADD}, "address mismatch")
    data.update(extra)
    require(set(data) == DONE and len(data) == 26, "unique rows")
    require([data[72], data[1023]] == REGIONS[-2:], "locator")
    require(all(0 <= a < b <= c < d <= SCALE and b*b+d*d <= SCALE*SCALE
                for a, b, c, d in data.values()), "ordered means")
    corner = [i for i, (a, b, c, d) in data.items()
              if a <= 4_000_000 <= b and c <= 35_000_000 <= d]
    require(sorted(corner) == [1280, 1281, 1296, 1297], "shared corner")
    return dict(sorted(data.items()))


def grid(data):
    """One point per open cell, edge and vertex. Double coordinates to avoid fractions."""
    boxes = list(data.values())

    def ticks(k):
        pts = sorted({0, SCALE} | {r[i] for r in boxes+REGIONS for i in (k, k+1)})
        return sorted({2*p for p in pts} | {a+b for a, b in zip(pts, pts[1:])})

    def inside(group, x, z):
        return any(2*a <= x <= 2*b and 2*c <= z <= 2*d for a, b, c, d in group)

    count = 0
    for x in ticks(0):
        for z in ticks(2):
            require(inside(boxes, x, z) == inside(REGIONS, x, z),
                    f"region mismatch at doubled coordinates {x}, {z}")
            count += 1
    return count


def fmt(i):
    return f"{i//SCALE}.{i%SCALE:08d}".rstrip("0").rstrip(".")


def draw(data):
    ink, muted = "#111111", "#444444"
    light, dark = "#eeeeee", "#b6b6b6"
    items = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1280" height="880" '
        'viewBox="0 0 1280 880" role="img" aria-labelledby="title desc">',
        '<title id="title">Where the 26 Lean proofs apply</title>',
        '<desc id="desc">Twenty-four adjacent rectangles form two overlapping bands. '
        'Two separate rectangles are shown on a locator of the ordered qubit means. '
        'Every boundary belongs to the shaded region.</desc>',
        '<rect width="1280" height="880" fill="white"/>',
        f'<g font-family="Helvetica, Arial, sans-serif" fill="{ink}">',
    ]
    put = items.append

    def label(x, y, s, size=19, align="start", bold=False, color=ink, attr=""):
        weight = "bold" if bold else "normal"
        put(f'<text x="{x:g}" y="{y:g}" text-anchor="{align}" font-weight="{weight}" '
            f'font-size="{size}" fill="{color}"{attr}>{escape(s)}</text>')

    def line(x1, y1, x2, y2, stroke=muted, width=1.5):
        put(f'<path d="M{x1:g} {y1:g} L{x2:g} {y2:g}" stroke="{stroke}" '
            f'stroke-width="{width}" fill="none"/>')

    def tile(i, x, y, w, h, fill, kind):
        a, b, c, d = data[i]
        put(f'<rect id="{kind}{i}" x="{x:g}" y="{y:g}" width="{w:g}" height="{h:g}" '
            f'stroke="{ink}" stroke-width="{1.25 if kind == "row" else 0.65}" fill="{fill}">'
            f'<title>Row {i}. {fmt(a)} ≤ x ≤ {fmt(b)}, {fmt(c)} ≤ z ≤ {fmt(d)}</title></rect>')

    def color(i):
        return dark if i in ADD else light

    label(112, 49, "24 adjoining rectangles", 29, bold=True)
    label(112, 79, "Both axes use the same scale. Numbers identify table rows.", 19, color=muted)
    line(850, 27, 850, 840, "#cccccc")
    # The left panel is an exact grid of quarter pixels.
    def pos(k):
        require((k*17600) % SCALE == 0, "drawing grid")
        return (k*17600//SCALE)/4

    for j in (25, 26.25, 27.5, 28.75, 30, 32.5, 35, 37.5, 40):
        y = 762-44*(j-25)
        line(107, y, 816, y, "#dddddd", 1)
        label(100, y+6, f"{j/100:g}", 18, "end")
    for j in range(0, 17, 4):
        x = 112+44*j
        line(x, 102, x, 768, "#dddddd", 1)
        label(x, 793, f"{j/100:g}", 19, "middle")
    label(464, 839, "Smaller absolute mean  x", 22, "middle", True)
    label(26, 432, "Larger absolute mean  z", 22, "middle", True,
          attr=' transform="rotate(-90 26 432)"')
    for i, (a, b, c, d) in data.items():
        if i in OUTSIDE:
            continue
        x, y, w, h = 112+pos(a), 762-pos(d-25_000_000), pos(b-a), pos(d-c)
        tile(i, x, y, w, h, color(i), "row")
        size = 15 if w < 60 else 17 if h < 38 else 19
        label(x+w/2, y+h/2+size*.34, str(i), size, "middle", True)
    put('<circle cx="288" cy="322" r="6" fill="black" stroke="white" stroke-width="2"/>')
    put('<rect x="473" y="115" width="331" height="574" fill="white"/>')
    label(495, 197, "Four rows meet at the dot", 22, bold=True)
    label(495, 231, "Each includes (0.04, 0.35).", 20)
    for j, (left, right) in enumerate([(1281, 1297), (1280, 1296)]):
        for k, i in enumerate([left, right]):
            tile_color = color(i)
            x, y = 496+138*k, 263+61*j
            put(f'<rect x="{x}" y="{y}" width="138" height="61" '
                f'stroke="black" fill="{tile_color}"/>')
            label(x+69, y+38, str(i), 21, "middle", True)
    put('<circle cx="634" cy="324" r="6" fill="black" stroke="white" stroke-width="2"/>')
    label(495, 458, "Which rows are new?", 22, bold=True)
    for j, (fill, name) in enumerate([(light, "21 earlier rows"), (dark, "5 additional rows")]):
        y = 500+44*j
        put(f'<rect x="496" y="{y-16}" width="29" height="20" fill="{fill}" stroke="{ink}"/>')
        label(538, y, name, 20)
    label(495, 615, "Every edge and every corner", 19)
    label(495, 643, "belongs to the closed region.", 19)
    label(889, 49, "All possible means", 28, bold=True)
    label(889, 79, "The shaded sector has x ≤ z.", 19, color=muted)
    # The sector has radius 348. Its arc ends on the line x = z.
    m = 348/(2**.5)
    put(f'<path d="M924 480 V132 A348 348 0 0 1 {924+m:.6f} {480-m:.6f} Z" '
        f'fill="#f5f5f5" stroke="{muted}" stroke-width="1.6"/>')
    line(924, 480, 1200, 480)
    label(909, 139, "1", 18, "end")
    label(909, 486, "0", 18, "end")
    label(924, 118, "z", 20, "middle", True)
    label(1210, 486, "x", 20, bold=True)
    label(1064, 204, "x² + z² ≤ 1", 18, "middle", color=muted)
    for i, (a, b, c, d) in data.items():
        tile(i, 924+348*a/SCALE, 480-348*d/SCALE,
             348*(b-a)/SCALE, 348*(d-c)/SCALE, color(i), "loc")
    line(937, 156, 969, 156, ink)
    label(976, 162, "1023", 18, bold=True)
    line(1017, 383, 1052, 390, ink)
    label(1060, 396, "72", 18, bold=True)
    line(952, 347, 989, 310)
    label(997, 314, "24 rows", 18, bold=True)
    label(889, 553, "Two separate rectangles", 25, bold=True)
    for i, y in [(72, 600), (1023, 733)]:
        a, b, c, d = data[i]
        put(f'<rect x="889" y="{y-16}" width="24" height="18" fill="{light}" stroke="{ink}"/>')
        label(924, y, f"Row {i}", 20, bold=True)
        label(889, y+35, f"{fmt(a)} ≤ x ≤ {fmt(b)}", 20)
        label(889, y+68, f"{fmt(c)} ≤ z ≤ {fmt(d)}", 20)
    put("</g>")
    put("</svg>")
    return "\n".join(items)+"\n"


def verify(rows):
    data = inputs(rows)
    count = grid(data)
    text = draw(data)
    doc = ET.fromstring(text)
    for kind, wanted in [("row", DONE-OUTSIDE), ("loc", DONE)]:
        found = [int(obj.attrib["id"][len(kind):]) for obj in doc.iter()
                 if obj.get("id", "").startswith(kind)]
        require(len(found) == len(set(found)) and set(found) == wanted, "map coverage")
    require(MAP.read_bytes() == text.encode(), "changed diagram")
    print(f"Compared 26 rectangles and four regions on {count} grid pieces.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="generated build directory")
    parser.add_argument("--write", type=Path, help="write the generated SVG to a new path")
    args = parser.parse_args()
    records = matrix_table.load(args.directory/"plans", args.directory/"CQC")
    if args.write:
        boxes = inputs(records)
        grid(boxes)
        with args.write.open("x") as output:
            output.write(draw(boxes))
    else:
        verify(records)
