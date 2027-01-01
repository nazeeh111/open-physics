"""Export exact rational coordinates of verified squares and draw the examples."""

from argparse import ArgumentParser
from collections import Counter
from csv import DictWriter
from fractions import Fraction as F
from io import StringIO
from pathlib import Path

from rect_check import decimal, leaves, point, read, verify
from rect_math import Domain, need

HERE = Path(__file__).resolve().parent
EXAMPLES = ("interior-flat", "interior-gap")
COLORS = {"site": "#dfe8ee", "order": "#76bcb4", "slope": "#f6bc75", "parent": "#b4acd5"}


def tiles(doc, proof):
    result = verify(doc, proof)
    D = Domain(doc)
    lo = D.point(point(proof["peak"]))
    info = {}

    def cap(box):
        upper, source = D.upper(box, lo, explain=True)
        info[box] = (upper, source)
        return upper

    rows = []
    for _, box, upper in leaves(proof["plane"], False, cap):
        a, b, c, e, d = box
        raw, source = info[box]
        price = max(F(1), upper / lo)
        need(price <= result["upper"], "tile exceeds global bound")
        rows.append(
            {
                "left": F(a, d),
                "right": F(b, d),
                "bottom": F(c, d),
                "top": F(e, d),
                "depth": d.bit_length() - 1,
                "method": "parent" if upper < raw else source,
                "Lambda_upper": decimal(price, True, 12),
            }
        )
    need(
        sum((r["right"] - r["left"]) * (r["top"] - r["bottom"]) for r in rows) == 4,
        "wrong total area",
    )
    return rows, result


def geometry(root, name):
    proof = read(root / (name + ".proof.json"))
    rows, result = tiles(read(root / (name + ".json")), proof)
    peak = point(proof["peak"])
    pair = None if proof["probe"] is None else list(map(point, proof["probe"][:2]))
    print(
        name,
        "peak",
        peak,
        float(peak),
        "probe",
        list(map(float, pair)) if pair else None,
        "depth",
        max(row["depth"] for row in rows),
        dict(Counter(row["method"] for row in rows)),
        flush=True,
    )
    return rows, result, peak, pair


def csv(rows):
    out = StringIO()
    writer = DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return out.getvalue()


def chart(root):
    data = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="900" height="600" viewBox="0 0 900 600" role="img" aria-labelledby="t d">',
        '<title id="t">Certifying the two probe coordinates</title>',
        (
            '<desc id="d">Two eight-site examples. Rectangles cover all possible probe pairs. '
            "Slope bounds close the diagonal near the left peak. Separate active regions on the right prove a gain.</desc>"
        ),
        '<rect width="900" height="600" fill="white"/>',
        '<g fill="#193045" font-family="Arial, Helvetica, sans-serif" font-size="15">',
        '<text x="450" y="33" text-anchor="middle" font-size="23" font-weight="bold">Two probe coordinates, two different conclusions</text>',
    ]

    def dot(x, y, r, color):
        data.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{color}" stroke="white" stroke-width="1.6"/>'
        )

    for k, name in enumerate(EXAMPLES):
        rows, result, t, pair = geometry(root, name)
        left = 66 + 432 * k
        top = 101
        width = 336
        mid = left + width // 2

        def X(x, left=left, width=width):
            return float(left + width * (x + 1) / 2)

        def Y(y, top=top, width=width):
            return float(top + width * (1 - y) / 2)

        label = "A. No strict quota" if k == 0 else "B. A strict quota"
        subtitle = (
            "Λ = 1" if result["upper"] == 1 else "Λ ≈ " + decimal(result["lower"], False, 5)
        )
        data.append(
            f'<text x="{mid}" y="63" font-size="18" font-weight="bold" text-anchor="middle">{label}</text>'
        )
        data.append(
            f'<text x="{mid}" y="86" text-anchor="middle">{subtitle}  ·  {len(rows)} squares</text>'
        )
        # Show each terminal cell. At high levels the drawn stroke narrows.
        paths = {s: [] for s in COLORS}
        borders = []
        for r in rows:
            x, y = X(r["left"]), Y(r["top"])
            size = X(r["right"]) - x
            if size < 0.03:
                continue
            path = f"M{x:.2f} {y:.2f}h{size:.2f}v{size:.2f}h-{size:.2f}Z"
            paths[r["method"]].append(path)
            if size >= 2:
                borders.append(path)
        data.append(
            f'<rect x="{left}" y="{top}" width="{width}" height="{width}" fill="#efeef0"/>'
        )
        for key, paths_ in paths.items():
            if paths_:
                data.append(
                    f'<path d="{"".join(paths_)}" fill="{COLORS[key]}" shape-rendering="crispEdges"/>'
                )
        data.append(
            f'<path d="{"".join(borders)}" fill="none" stroke="#ffffff" stroke-width="0.85"/>'
        )
        data.append(
            f'<rect x="{left}" y="{top}" width="{width}" height="{width}" fill="none" stroke="#35546c"/>'
        )
        data.append(
            f'<path d="M{left} {top + width}l{width} -{width}" stroke="#475f71" stroke-dasharray="5 4"/>'
        )
        for t0, v in [(-1, "−1"), (0, "0"), (1, "1")]:
            data.append(f'<text x="{X(t0)}" y="461" text-anchor="middle">{v}</text>')
            data.append(f'<text x="{left - 12}" y="{Y(t0) + 5}" text-anchor="end">{v}</text>')
        data.append(
            f'<text x="{mid}" y="484" text-anchor="middle" font-style="italic">x</text>'
        )
        data.append(
            f'<text x="{left - 41}" y="{top + width // 2 + 4}" font-style="italic">y</text>'
        )
        dot(X(t), Y(t), 5.5, "#162a3e")
        if pair and result["decision"] == "strict":
            dot(X(pair[0]), Y(pair[1]), 6.5, "#ac2954")
    for pos, key, label in [
        (162, "site", "Site maxima"),
        (370, "order", "Stable prefix"),
        (580, "slope", "Centered slopes"),
    ]:
        data.append(
            f'<rect x="{pos}" y="510" width="17" height="17" fill="{COLORS[key]}" stroke="#657a84" stroke-width="0.5"/>'
        )
        data.append(f'<text x="{pos + 25}" y="524">{label}</text>')
    for pos, color, label in [
        (213, "#162a3e", "Full-product probe (t, t)"),
        (482, "#ac2954", "Strict lower witness (x, y)"),
    ]:
        dot(pos, 552, 6.5, color)
        data.append(f'<text x="{pos + 14}" y="557">{label}</text>')
    data.append(
        '<text x="450" y="586" font-size="13" text-anchor="middle" fill="#486171">The dashed line is x = y. Subpixel detail is omitted. Exact coordinates are available from rect_geometry.py.</text>'
    )
    data.append("</g></svg>")
    return "\n".join(data) + "\n"


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=HERE / "cases")
    p.add_argument("--case", help="case name for a CSV export")
    p.add_argument("--output", type=Path, help="new file, defaults to a read-only SVG check")
    a = p.parse_args()
    if a.case:
        need(a.output is not None, "choose a new output CSV")
        content = csv(geometry(a.root, a.case)[0])
    else:
        content = chart(a.root)
    if a.output:
        with a.output.open("x", encoding="utf8", newline="") as f:
            f.write(content)
    else:
        need((HERE / "squares.svg").read_bytes() == content.encode(), "figure changed")
        print("Verified square illustration.")
