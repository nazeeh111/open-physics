"""Check the hosted 327-row selection and reproduce the monochrome map.

The two saved Lean source digests come from GitHub Actions run 53086465131.
The map uses the same integer endpoints as the computer-assisted proof.
This script checks source identity and geometry. It invokes no proof kernel.
"""
from pathlib import Path
from xml.etree import ElementTree
from xml.sax.saxutils import escape
from hashlib import sha256
import argparse
import gzip
import json
import re

HERE = Path(__file__).resolve().parent
EXPECTED = "3a79e60e8d45e083bd8ad0d4f3e924434b431d640c00545f824f17cef3f27737"
SECTOR = "33318e23efa498cec4a3ed049b37764763e12a2f7fe5518ad1651ceab3bd5168"


def require(ok, issue):
    if not ok:
        raise ValueError(issue)


def read_inputs(data):
    cert = HERE/"hosted/RestoredRows.lean"
    require(sha256(cert.read_bytes()).hexdigest() == EXPECTED, "hosted joint source")
    text = cert.read_text()
    literal = re.search(r"def ids : List Address := (\[[0-9,]+\])", text)[1]
    numbers = json.loads(literal)
    require(numbers == sorted(set(numbers)) and len(numbers) == 327, "address set")
    check = re.findall(r"apply step (\d+) Checked.matrix(\d+) Checked.disk(\d+)", text)
    require([tuple(map(int, row)) for row in check] == [(i, i, i) for i in numbers], "pairs")
    sector = HERE/"hosted/ClosedRows1272To1352.lean"
    require(sha256(sector.read_bytes()).hexdigest() == SECTOR, "80-row source")
    require(set(range(1272, 1352)) <= set(numbers), "full first block")
    require(sha256((data/"inputs.sha256").read_bytes()).hexdigest() ==
            "88f7405c999766c9b365189d5a4925111f2ddf453e166cfe3fb553d7b4f4c698", "inputs")
    tags = {n: h for h, n in (t.split("  ") for t in (data/"inputs.sha256").read_text().splitlines())}
    rows = []
    for tile in sorted((data/"tiles").glob("*.gz")):
        require(sha256(tile.read_bytes()).hexdigest() == tags["anc/tiles/"+tile.name], tile)
        raw = json.loads(gzip.decompress(tile.read_bytes()))
        for box, _ in raw["rectangles"]:
            require(len(box) == 4 and all(type(v) is int for v in box), box)
            rows.append(tuple(box))
    require(len(rows) == len(set(rows)) == 1753, "cover size")
    return literal, {i: rows[i] for i in numbers}


UNIT = 100000000
PRIOR = {72, 1023, *range(1272, 1283), *range(1288, 1299), 1306, 1331}


def hit(rows, x, z):
    return [i for i, (a,b,c,d) in rows.items() if a <= x <= b and c <= z <= d]


def audit(rows):
    require(len(PRIOR) == 26 and PRIOR <= set(rows), "26-row subcover")
    require(hit(rows, 4000000, 35000000) == [1280, 1281, 1296, 1297], "shared corner")
    require(hit(rows, 6000000, 34000000) == [1296], "interior")
    require(hit(rows, 16000000, 50000000) == [1351, 1409, 1410, 1511], "other corner")
    require(not hit(rows, 25000000, 35000000), "outside this subcover")
    group = [rows[i] for i in range(1272,1352)]
    require(all(0 <= a < b <= 16000000 and 25000000 <= c < d <= 50000000
                for a,b,c,d in group), "coordinates of first block")
    require(sum((b-a)*(d-c) for a,b,c,d in group) == UNIT**2//25, "area")
    # Test one representative of every open face and edge, plus every vertex.
    def grid(k):
        v = sorted({x for box in group for x in box[k:k+2]})
        return [2*x for x in v]+[x+y for x,y in zip(v,v[1:])]
    for x in grid(0):
        for z in grid(2):
            require(any(2*a <= x <= 2*b and 2*c <= z <= 2*d for a,b,c,d in group),
                    "hole in the indicated block")
    require(all(0 <= a < b and UNIT//5 <= c < d and b*b+d*d <= UNIT**2
                for a,b,c,d in rows.values()), "circle and lower edge")
    require(sum(b > c for a,b,c,d in rows.values()) == 4, "diagonal clipping")


def draw(rows):
    items = ['<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="710" '
             'viewBox="0 0 1200 710" role="img" aria-labelledby="title description">',
             '<title id="title">The 327 rectangles checked together in Lean</title>',
             '<desc id="description">Absolute means are ordered with x no greater than z. '
             'The right panel enlarges the lower part of the verified region. '
             'The darker rectangles are the 26 in the smaller proof. '
             'The point at 0.04 and 0.35 is shared by four of them.</desc>',
             '<rect width="1200" height="710" fill="white"/>',
             '<g font-family="Georgia, DejaVu Serif, serif" fill="#111111">']
    put = items.append

    def label(x, y, s, size=19, anchor="start", bold=False):
        weight = ' font-weight="bold"' if bold else ""
        put(f'<text x="{x:g}" y="{y:g}" font-size="{size}" text-anchor="{anchor}"'
            f'{weight}>{escape(s)}</text>')

    def line(x,y,u,v,tone="#222222",weight=1,dash=""):
        style = f' stroke-dasharray="{dash}"' if dash else ""
        put(f'<path d="M{x:g} {y:g}L{u:g} {v:g}" stroke="{tone}" '
            f'stroke-width="{weight}"{style}/>')

    label(72, 45, "All ordered qubit means", 26, bold=True)
    label(72, 78, "Every shaded row includes its edges.", 18)
    label(591, 45, "A closer view of the checked rows", 26, bold=True)
    label(591, 78, "The black outline encloses 80 adjoining rectangles.", 18)
    for tag, x0, y0, width, height, xmax, zmin, zmax in [
            ("all", 78, 570, 365, 450, .8111111111111111, 0., 1.),
            ("detail", 597, 570, 540, 450, .27, .2, .65)]:
        def x(v):
            return x0+width*v/xmax

        def y(v):
            return y0-height*(v-zmin)/(zmax-zmin)

        zoom = tag=="detail"
        put(f'<defs><clipPath id="clip-{tag}">')
        if zoom:
            put(f'<path d="M{x(0)} {y(.2)}H{x(.2)}L{x(.27)} {y(.27)}V{y(.65)}H{x(0)}Z"/>')
        else:
            side = 1/2**.5
            put(f'<path d="M{x(0)} {y(0)}V{y(1)}A450 450 0 0 1 {x(side)} {y(side)}Z"/>')
        put(f'</clipPath></defs><g clip-path="url(#clip-{tag})">')
        put(f'<rect x="{x0}" y="{y0-height}" width="{width}" height="{height}" fill="#f7f7f7"/>')
        xt = [.0,.05,.10,.15,.20,.25] if zoom else [0,.2,.4,.6]
        zt = [.2,.25,.3,.35,.4,.45,.5,.55,.6,.65] if zoom else [0,.2,.4,.6,.8,1]
        for tick in xt:
            line(x(tick),y(zmin),x(tick),y(zmax),"#dddddd")
        for tick in zt:
            line(x(0),y(tick),x(xmax),y(tick),"#dddddd")
        for i,(a,b,c,d) in rows.items():
            a,b,c,d = (v/UNIT for v in (a,b,c,d))
            color = "#353535" if i in PRIOR else "#aaaaaa"
            edge = "#ffffff" if zoom else color
            weight = .75 if zoom else 0
            put(f'<rect id="{tag}-{i}" x="{x(a):.6f}" y="{y(d):.6f}" '
                f'width="{x(b)-x(a):.6f}" height="{y(c)-y(d):.6f}" stroke="{edge}" '
                f'stroke-width="{weight}" fill="{color}"><title>Row {i}</title></rect>')
        put('</g>')
        line(x(0),y(zmin),x(0),y(zmax))
        if zoom:
            line(x(0),y(zmax),x(.27),y(zmax))
            line(x(.27),y(zmax),x(.27),y(.27))
            line(x(.2),y(.2),x(.27),y(.27))
            line(x(0),y(.2),x(.2),y(.2))
            put(f'<rect x="{x(0)}" y="{y(.5)}" width="{x(.16)-x(0)}" '
                f'height="{y(.25)-y(.5)}" fill="none" stroke="black" stroke-width="2.7"/>')
            put(f'<circle cx="{x(.04)}" cy="{y(.35)}" r="6.5" fill="black" '
                'stroke="white" stroke-width="2"/>')
            line(x(.04)+7,y(.35),x(.241),y(.35),"#111111",1.3)
            line(x(.241),y(.35),x(.241),y(.43),"#111111",1.3)
            label(x(.237),y(.46),"Four rows",17,"middle",True)
            label(x(.237),y(.44),"meet here",17,"middle")
        else:
            put(f'<path d="M{x(0)} {y(1)}A450 450 0 0 1 {x(side)} {y(side)}L{x(0)} {y(0)}" '
                'fill="none" stroke="black" stroke-width="1.5"/>')
            put(f'<rect x="{x(0)}" y="{y(.65)}" width="{x(.27)-x(0)}" height="{y(.2)-y(.65)}" '
                'fill="none" stroke="black" stroke-width="1.8" stroke-dasharray="5 4"/>')
            label(220,207,"x² + z² ≤ 1",19)
            label(292,418,"Detail at right",18)
            line(202,412,282,412,dash="5 4")
            line(x(0),y(0),x(.71),y(0))
        for v in xt:
            label(x(v),603,f"{v:g}",17,"middle")
        for v in zt:
            label(x0-11,y(v)+6,f"{v:g}",17,"end")
        label(x0-19,109,"z",19,"end",True)
        label(x0+(width if zoom else 317)+4,603,"x",19,"end",True)
    put('<rect x="75" y="639" width="22" height="18" fill="#353535"/>')
    label(108,655,"26 rows in the smaller proof",18)
    put('<rect x="439" y="639" width="22" height="18" fill="#aaaaaa"/>')
    label(474,655,"301 further rows",18)
    label(745,655,"x is the smaller absolute mean, z the larger.",18)
    label(75,690,"Unshaded points can be covered by other proofs. All coordinates are dimensionless.",17)
    put('</g></svg>')
    text = "\n".join(items)+"\n"
    svg = ElementTree.fromstring(text)
    for name in ("all", "detail"):
        ids = [int(e.get("id").split("-")[1]) for e in svg.iter()
               if e.get("id","").startswith(name+"-")]
        require(ids == list(rows), "diagram rows")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=HERE.parents[1]/"checks/cover")
    parser.add_argument("--write", action="store_true", help="recreate the checked diagram")
    args = parser.parse_args()
    _, rows = read_inputs(args.data)
    audit(rows)
    svg = draw(rows)
    target = HERE.parent/"hosted-regions.svg"
    if args.write:
        target.write_text(svg)
    require(target.read_text() == svg, "different diagram")
    print("Verified the 327-row source, the 80-row block, corners and all diagram entries.")


if __name__ == "__main__":
    main()
