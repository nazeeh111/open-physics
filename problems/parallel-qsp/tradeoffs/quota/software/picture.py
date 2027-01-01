"""Reconstruct the squares and prepare a TeX picture from the rational covers."""
from pathlib import Path
from argparse import ArgumentParser
from fractions import Fraction
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "fast"))
from rect_geometry import geometry

KEYS = ("interior-flat", "interior-gap")


def put(t):
    return ("%0.6f" % float(t)).rstrip("0").rstrip(".")


def panel(name, index):
    rows, result, peak, witness = geometry(HERE / "fast" / "cases", name)
    lines = [r"\begin{scope}[xshift=" + str(index * 6.85) + "cm]"]
    lines.append(r"\fill[pGrid!45] (0,0) rectangle (5.26,5.26);")
    def at(x):
        return (x + 1) * Fraction(263, 100)
    colors = {"site": "pGrid!62", "order": "pTeal!51", "slope": "pRust!47"}
    for row in rows:
        x, y = at(row["left"]), at(row["bottom"])
        side = at(row["right"]) - x
        # A subpixel square shrinks to a point at the scale of the figure.
        if side < Fraction(1, 500):
            continue
        color = colors[row["method"]]
        edge = ",draw=white,line width=.20pt" if side > Fraction(1, 50) else ""
        lines.append(fr"\path[fill={color}{edge}] ({put(x)},{put(y)}) rectangle "
                     fr"({put(x+side)},{put(y+side)});")
    lines.append(r"\draw[pInk,line width=.44pt] (0,0) rectangle (5.26,5.26);")
    lines.append(r"\draw[pInk,dashed,line width=.4pt] (0,0)--(5.26,5.26);")
    pos = put(at(peak))
    lines.append(fr"\filldraw[fill=pInk,draw=white,line width=.5pt] ({pos},{pos}) circle (2.5pt);")
    if witness:
        x, y = map(at, witness)
        lines.append(fr"\filldraw[fill=pRust,draw=white,line width=.6pt] ({put(x)},{put(y)}) circle (2.6pt);")
    for t in (-1, 0, 1):
        u = put(at(t))
        tick = "{$" + str(t) + "$};"
        lines.append(fr"\node[anchor=north] at ({u},-.05) " + tick)
        lines.append(fr"\node[anchor=east] at (-.05,{u}) " + tick)
    title = "No strict bound" if not index else "A strict bound"
    text = r"\Lambda=1" if not index else r"\Lambda\simeq 1.41132"
    lines.append(r"\node[pHeader] at (2.63,6.13) {" + title + "};")
    lines.append(r"\node at (2.63,5.67) {$" + text + r"$ \quad " + str(len(rows)) + " squares};")
    lines.append(r"\end{scope}")
    return lines


def body():
    lines = [r"\begin{figure}[tb]", r"\centering", r"\begin{tikzpicture}[pFigure]"]
    for index, name in enumerate(KEYS):
        lines.extend(panel(name, index))
    for x, color, text in [(0, "pGrid!62", "Site maxima"), (4.1, "pTeal!51", "Fixed row"),
                           (8.1, "pRust!47", "Centered slopes")]:
        lines.append(r"\fill[" + color + "] (" + str(x) + r",-.99) rectangle +(.34,.24);")
        lines.append(r"\node[anchor=west] at (" + put(x+.48) + r",-.87) {" + text + "};")
    lines += [r"\end{tikzpicture}",
              r"\caption{Two degree-eight examples. Both axes run from",
              r"$-1$ to $1$. A square represents a range of probe pairs",
              r"$(x,y)$, with $x$ horizontal. The dark point tests the",
              r"full product. The rust point near the upper edge at right proves",
              r"a strict gain. The arithmetic uses every square, including",
              r"those too small to draw.}",
              r"\label{fig:cert}", r"\end{figure}"]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    out = (HERE.parent.parent if HERE.parent.name == "anc" else HERE.parent) / "squares.tex"
    source = body()
    if args.write:
        out.write_text(source, encoding="utf-8")
    if source != out.read_text(encoding="utf-8"):
        raise ValueError("The two-rectangle display differs from the checked data")
    print("Verified diagram against both full covers.")
