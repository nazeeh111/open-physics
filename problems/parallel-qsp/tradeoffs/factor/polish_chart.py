"""Rebuild or check the row-aligned log-scale comparison in POLISH.md."""

import csv
from html import escape
from math import log10
from pathlib import Path
from sys import argv

HERE = Path(__file__).resolve().parent / "polish"
LABELS = {
    "mixed32": "32 mixed sites",
    "mixed128": "128 mixed sites",
    "mixed1024": "1,024 mixed sites",
    "slack": "Spare degree",
    "purity": "Purity window",
    "counts": "Six trillion roots",
    "wave": "64 oscillatory sites",
    "cloud": "Tuned cloud",
    "tilted": "Untuned cloud",
    "five": "Five sites, radius ½",
}


def create():
    with (HERE / "results.csv").open(newline="", encoding="utf8") as stream:
        data = {item["case"]: item for item in csv.DictReader(stream)}
    if set(data) != set(LABELS):
        raise ValueError("benchmark rows differ")
    out = [
        ('<svg xmlns="http://www.w3.org/2000/svg" width="880" height="493" '
        'viewBox="0 0 880 493" role="img" aria-labelledby="title desc">'),
        '<title id="title">Product of factor norms relative to the original norm</title>',
        ('<desc id="desc">Ten exact interval comparisons. Polish lowers the cost '
        "on nine inputs, retaining the cyclic split on the untuned cloud.</desc>"),
        '<rect width="880" height="493" fill="#fff"/>',
        '<g font-family="system-ui,sans-serif" font-size="14" fill="#16364a">',
        '<text x="18" y="32" font-size="20" font-weight="bold">Balanced split cost K</text>',
        '<text x="18" y="57">Smaller is better. Each gridline to the right multiplies the cost by ten.</text>',
        '<g font-weight="bold">',
        '<text x="18" y="91">Input</text>',
        '<text x="744" y="91" text-anchor="end" fill="#9a3d16">Cyclic</text>',
        '<text x="851" y="91" text-anchor="end" fill="#006565">Polish</text>',
        "</g>",
    ]
    for j in range(5):
        x = 204 + 99 * j
        out.extend(
            (
                f'<path d="M{x},99 V451" stroke="#d2dfe4"/>',
                f'<text x="{x}" y="91" text-anchor="middle">{10**j:,}</text>',
            )
        )

    def num(v):
        if v < 1.0000000001:
            return "1"
        return f"{v:,.3f}" if v >= 1.001 else "≈1"

    for index, (name, label) in enumerate(LABELS.items()):
        row = data[name]
        a, b = float(row["cyclic_hi"]), float(row["K_hi"])
        if not 1 <= b <= a:
            raise ValueError("inconsistent displayed endpoints")
        x, y = 204 + 99 * log10(a), 204 + 99 * log10(b)
        h = 119 + 35 * index
        out.extend(
            (
                f'<text x="18" y="{h + 5}">{escape(label)}</text>',
                f'<path d="M{y:.3f},{h} H{x:.3f}" stroke="#7f9ca2" stroke-width="2"/>',
                f'<circle cx="{x:.3f}" cy="{h}" r="6" stroke="#9a3d16" stroke-width="2" fill="#fff"/>',
                f'<rect x="{y - 3.8:.3f}" y="{h - 3.8:.1f}" width="7.6" height="7.6" fill="#006565"/>',
                f'<text x="744" y="{h + 5}" text-anchor="end" fill="#9a3d16">{num(a)}</text>',
                f'<text x="851" y="{h + 5}" text-anchor="end" fill="#006565">{num(b)}</text>',
            )
        )
    out.extend(
        (
            '<path d="M18,451 H851" stroke="#b6c9cd"/>',
            ('<text x="18" y="477" font-size="13">Squares show polish. Circles show cyclic. '
            "The two marks coincide for the untuned cloud. Numbers are rounded.</text>"),
            "</g></svg>",
        )
    )
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    path = HERE / "comparison.svg"
    if argv[1:] == ["--write"]:
        path.write_text(create(), encoding="utf8")
    elif argv[1:] or path.read_text(encoding="utf8") != create():
        raise SystemExit("unexpected arguments or figure differs")
    print("Verified comparison figure for ten cases.")
