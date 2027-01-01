"""Recreate the two grayscale illustrations from the paper's numerical data.

This program reads the actual plotted coordinates in the LaTeX source.
Run with --write to regenerate the illustrations, or without arguments
to compare both files byte for byte. The figures are explanatory only.
"""
from pathlib import Path
import argparse
import re
from xml.etree import ElementTree

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[1]/"paper"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read(tex):
    levels = re.findall(r"% Level ([\d.]+) bits\n\\fill\[black!(\d+)\] "
                        r"plot coordinates \{\n([^}]+)\} -- cycle;", tex)
    check([float(x) for x, _, _ in levels] == [.45, .36, .28, .22, .17, .13, .105],
          "seven levels")

    def points(body, count):
        seq = [(float(x), float(y)) for x, y in re.findall(r"\(([^,]+),([^)]+)\)", body)]
        check(len(seq) == count and all(max(abs(x), abs(y)) <= 1 for x, y in seq), count)
        return seq

    lines = re.findall(r"\\def\\(same|opp)curve\{%([^}]+)\}", tex)
    curves = {name: points(body, 101) for name, body in lines}
    for name, y in (("same", .255040819), ("opp", .534266076)):
        series = curves[name]
        check(series[0] == (0, .090934303) and series[-1] == (1, y), name)
        check(all(x == j/100 and 0 < z <= y for j, (x, z) in enumerate(series)), name)
    return [(int(tone), points(body, 192)) for _, tone, body in levels], curves


def gray(percent):
    return "#"+3*f"{round(255*(1-percent/100)):02x}"


def vertices(data, left, bottom, width, height):
    return " ".join(f"{left+x*width:.3f},{bottom-y*height:.3f}" for x, y in data)


def field(levels):
    data = [f'<rect width="400" height="400" fill="{gray(54)}"/>']
    for tone, seq in levels:
        coords = vertices(seq, 200, 200, 200, 200)
        data.append(f'<polygon fill="{gray(tone)}" points="{coords}"/>')
    return "\n".join(data)


def svg(width, height, title, description, items):
    source = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" '
              f'width="{width}" height="{height}" role="img" aria-labelledby="title desc">\n'
              f'<title id="title">{title}</title>\n<desc id="desc">{description}</desc>\n'
              + "\n".join(items) + "\n</svg>\n")
    ElementTree.fromstring(source)
    return source.encode()


def images(tex):
    levels, curves = read(tex)
    title = "Two fixed probability tables and a varying information gap"
    description = ("The gap is smallest at the center, 0.09093 bit. "
                   "The matching-sign corners give 0.25504 bit. "
                   "The opposite-sign corners give the largest gap, 0.53427 bit.")
    yield "signal-levels.svg", svg(400, 400, title, description, [field(levels)])
    items = ['<rect width="1100" height="485" fill="white"/>',
             '<g font-family="Georgia, DejaVu Serif, serif" fill="#111111" font-size="19">',
             '<text x="50" y="41" font-weight="bold" font-size="24">All compatible signals</text>',
             '<text x="489" y="41" font-weight="bold" font-size="24">Gap in bits along the two diagonals</text>',
             '<g transform="translate(64 81) scale(.8)">', field(levels),
             '<path d="M0 200H400M200 0V400" stroke="#555555" stroke-dasharray="3 6"/>',
             '<path d="M0 0L400 400" stroke="#111111" stroke-width="2"/>',
             '<path d="M0 400L400 0" stroke="#111111" stroke-width="2" stroke-dasharray="10 6"/>',
             '<rect width="400" height="400" fill="none" stroke="black" stroke-width="1.6"/>',
             '<circle cx="0" cy="0" r="7" stroke="white" stroke-width="2"/>',
             '<circle cx="400" cy="400" r="7" stroke="white" stroke-width="2"/>',
             '<circle cx="0" cy="400" r="7" fill="white" stroke="black" stroke-width="2"/>',
             '<circle cx="400" cy="0" r="7" fill="white" stroke="black" stroke-width="2"/>',
             '<rect x="194" y="194" width="12" height="12"/></g>',
             '<g text-anchor="middle">']
    for j, label in enumerate(["−1", "0", "1"]):
        items.append(f'<text x="{64+160*j}" y="431">{label}</text>')
        items.append(f'<text x="37" y="{407-160*j}">{label}</text>')
    for j, label in enumerate(["0", "¼", "½", "¾", "1"]):
        items.append(f'<text x="{516+116*j}" y="431">{label}</text>')
    items.extend(['<text x="224" y="465">Hidden coordinates, normalized</text>',
                  '<text x="748" y="465">Fraction of the distance to a corner</text></g>'])
    for j in range(1, 6):
        y = 401-58*j
        items.append(f'<text x="501" y="{y+6}" text-anchor="end">0.{j}</text>')
        items.append(f'<path d="M516 {y}H980" stroke="#cccccc"/>')
    items.append('<path d="M516 77V401H980" fill="none" stroke="black" stroke-width="1.5"/>')
    for name, dash in (("opp", ""), ("same", ' stroke-dasharray="9 6"')):
        pts = vertices(curves[name], 516, 401, 464, 580)
        y = 401-580*curves[name][-1][1]
        style = ' fill="white"' if name == "same" else ""
        items.append(f'<polyline points="{pts}" fill="none" stroke="black" stroke-width="3"{dash}/>')
        items.append(f'<circle cx="980" cy="{y:.3f}" r="5" stroke="black" stroke-width="2"{style}/>')
        items.append(f'<text x="995" y="{y+6:.3f}">{curves[name][-1][1]:.4f}</text>')
    items.extend(['<text x="685" y="141">Opposite signs</text>',
                  '<path d="M844 136H962" stroke="black"/>',
                  '<text x="718" y="372">Matching signs</text>',
                  '<path d="M877 365L914 306" stroke="black"/>',
                  '<rect x="511" y="343.257" width="10" height="10"/>',
                  '<text x="529" y="320">Real signals</text></g>'])
    yield "fixed-data.svg", svg(1100, 485, title, description, items)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    for name, data in images((PAPER/"verification.tex").read_text()):
        file = HERE/name
        if args.write:
            file.write_bytes(data)
        check(file.read_bytes() == data, name)
        print("Verified", name)


if __name__ == "__main__":
    main()
