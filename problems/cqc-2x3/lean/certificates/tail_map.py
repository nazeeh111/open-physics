"""Draw the two different domains in the proof at address 1023.

Only the first picture locates qubit means. The last two use the
horizontal argument of the disk test and a normalized rectangle
coordinate. The drawing and its readback use rational arithmetic.
"""
import argparse
from fractions import Fraction as F
from pathlib import Path
import sys
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import matrix_table
from record_replay import require

MAP = HERE.parent/"tail-cells.svg"
N = 10**8


def inputs(dest):
    rows = matrix_table.load(dest/"plans", dest/"CQC")
    name, data = rows[1023]
    require(name == "rT02_0008", "address")
    raw = (dest/"tight/T02_0008-1.tree").read_text()
    lines = iter(raw.splitlines())
    leaves = []

    def visit(a, b, c, d):
        node = next(lines, "")
        if node == "x":
            visit(a, (a+b)/2, c, d)
            visit((a+b)/2, b, c, d)
        elif node == "u":
            visit(a, b, c, (c+d)/2)
            visit(a, b, (c+d)/2, d)
        else:
            bits = node.split()
            require(len(bits) >= 3 and bits[0] == "p" and bits[2] in ["N", "F"], "leaf")
            leaves.append((a, b, c, d, bits[2]))

    visit(F(0), F(1), F(-1), F(1))
    require(next(lines, None) is None and len(leaves) == 26, "all leaves")
    require(sum((b-a)*(d-c) for a, b, c, d, _ in leaves) == 2, "full area")
    for i, (a, b, c, d, _) in enumerate(leaves):
        require(0 <= a < b <= 1 and -1 <= c < d <= 1, "domain")
        for e, f, g, h, _ in leaves[:i]:
            require(max(a, e) >= min(b, f) or max(c, g) >= min(d, h), "overlap")
    return data["box"], leaves


def num(v):
    q = F(v)*10**6
    require(q.denominator == 1 and q >= 0, "lossless decimal")
    a, b = divmod(q.numerator, 10**6)
    return f"{a}.{b:06}".rstrip("0").rstrip(".")


def draw(box, leaves):
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1096" height="492" '
           'viewBox="0 0 1096 492" role="img" aria-labelledby="title desc">',
           '  <title id="title">The two domains of the check at row 1023</title>',
           '  <desc id="desc">The qubit means range over one closed rectangle. '
           'The separate disk calculation subdivides the full interval from minus one to one. '
           'Four of the narrowest columns are also cut in half vertically.</desc>',
           '  <rect width="1096" height="492" fill="white"/>',
           '  <g font-family="Arial, Helvetica, sans-serif" fill="#163447" font-size="16">']
    ink = 'stroke="#173a4b" stroke-width="1.4"'
    grid = 'stroke="#c5d5dc" stroke-width="1" stroke-dasharray="4 4"'
    bold = 'font-weight="bold"'
    title = 'font-size="21" '+bold

    def text(x, y, body, anchor="middle", style=""):
        s = " "+style if style else ""
        out.append(f'    <text x="{x}" y="{y}" text-anchor="{anchor}"{s}>{body}</text>')

    def line(path, stroke=ink):
        out.append(f'    <path d="{path}" {stroke} fill="none"/>')

    def rect(name, x, y, w, h, fill, outline):
        out.append(f'    <rect id="{name}" x="{num(x)}" y="{num(y)}" width="{num(w)}" '
                   f'height="{num(h)}" fill="{fill}" {outline}/>')

    text(26, 35, "A    Measured qubit means", "start", title)
    text(26, 65, "Which states the theorem covers", "start")
    text(484, 35, "B    Disk calculation for row 1023", "start", title)
    text(484, 65, "The argument ξ runs through every possible value.", "start")
    line("M450 20V470", 'stroke="#b8cbd1"')
    for j, label in enumerate(["0", "0.01", "0.02", "0.03", "0.04"]):
        x = 92+78*j
        line(f"M{x} 117V368", grid)
        line(f"M{x} 366v6")
        text(x, 393, label)
    for j, label in enumerate(["0.927", "0.929", "0.931", "0.933"]):
        y = 366-80*j
        line(f"M92 {y}H407", grid)
        line(f"M86 {y}h6")
        text(78, y+5, label, "end")
    a, b, c, d = box
    rect("row1023", 92+F(7800*a, N), 366-F(40000*(d-92700000), N),
         F(7800*(b-a), N), F(40000*(d-c), N), "#bce0d4", 'stroke="#105b52" stroke-width="2"')
    line("M92 117V366H410")
    text(38, 103, "Larger mean z", "start", bold)
    text(248, 430, "Smaller mean x", "middle", bold)
    out.append('    <circle cx="248" cy="246" r="5.5" fill="#173a4b"/>')
    text(248, 225, "(0.02, 0.93)", "middle", bold)
    text(27, 468, "Every edge belongs to the region.", "start")
    colors = {"N": "#efba72", "F": "#bed9eb"}
    for detail, y0, scale, start, height in [(False, 139, 256, F(-1), 70),
                                               (True, 294, 2048, F(3, 4), 88)]:
        label = "Final eighth, enlarged" if detail else "Full interval"
        text(539, y0-18, label, "start", bold)
        prefix = "zoom" if detail else "leaf"
        for j, (a, b, c, d, probe) in enumerate(leaves):
            if c < start:
                require(d <= start, "zoom on an exact cut")
                continue
            rect(prefix+str(j), 539+(c-start)*scale, y0+height*(1-b), scale*(d-c),
                 height*(b-a), colors[probe], 'stroke="#27455b" stroke-width="1.1"')
        texts = ["3/4", "13/16", "7/8", "15/16", "1"] if detail else ["−1", "−0.5", "0", "0.5", "1"]
        for j, s in enumerate(texts):
            x = 539+128*j
            line(f"M{x} {y0+height}v5")
            text(x, y0+height+24, s)
        text(526, y0+5, "1", "end")
        text(526, y0+height+5, "0", "end")
        text(498, y0+height//2+5, "u", "middle", bold)
    line("M987 131v-8h64v8")
    text(1019, 114, "1/8")
    text(1068, 233, "ξ", "middle", bold)
    text(1068, 406, "ξ", "middle", bold)
    for j, (key, s) in enumerate([("F", "Away from contact"), ("N", "Near contact")]):
        x = 537+280*j
        rect("key"+key, x, 447, 24, 17, colors[key], ink)
        text(x+36, 461, s, "start")
    out.extend(["  </g>", "</svg>"])
    return "\n".join(out)+"\n"


def validate(svg, box, leaves):
    root = ET.fromstring(svg)
    nodes = {v.get("id"): v for v in root if v.get("id")}
    for v in root.iter():
        if v.get("id") and v.tag.endswith("}rect"):
            require(v.get("id") not in nodes, "duplicate rectangle")
            nodes[v.get("id")] = v

    def dims(key):
        return [F(nodes[key].get(k)) for k in ["x", "y", "width", "height"]]

    x, y, w, h = dims("row1023")
    require([(x-92)*N/7800, (x+w-92)*N/7800, 92700000+(366-y-h)*N/40000,
             92700000+(366-y)*N/40000] == box, "row readback")
    require(sum(k.startswith("leaf") for k in nodes) == 26, "full drawing")
    require(sum(k.startswith("zoom") for k in nodes) == 14, "inset")
    for j, (a, b, c, d, probe) in enumerate(leaves):
        for key, ybase, height, left, scale in [("leaf", 209, 70, -1, 256),
                                                   ("zoom", 382, 88, F(3, 4), 2048)]:
            if c < left:
                continue
            n = key+str(j)
            x, y, w, h = dims(n)
            require(((ybase-y-h)/height, (ybase-y)/height, left+(x-539)/scale,
                     left+(x+w-539)/scale) == (a, b, c, d), n)
            require(nodes[n].get("fill") == nodes["key"+probe].get("fill"), "color "+n)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="prepared seven_replay.py directory")
    p.add_argument("--write", type=Path, help="create a new vector image")
    args = p.parse_args()
    box, leaves = inputs(args.directory)
    svg = draw(box, leaves)
    validate(svg, box, leaves)
    if args.write:
        with args.write.open("xb") as f:
            f.write(svg.encode())
    else:
        require(MAP.read_bytes() == svg.encode(), "drawing differs")
    print("Checked all four endpoints, 26 cells and 14 enlarged cells.")


if __name__ == "__main__":
    main()
