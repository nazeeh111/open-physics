"""Check the printed table and plotted coordinates by dyadic norm brackets.

Run in the source tree or its extracted archive with the Python standard
library. With --write, regenerate the file data.tex.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from check import CASES, UNIT, check, norm_box
from family import read_input, read_json, upper_index

HERE = Path(__file__).resolve().parent.parent
ROOT = HERE if (HERE / "effective.tex").exists() else HERE.parent
DATA = ROOT / "data.tex"


def scaled(lo, hi, places, offset=F(0)):
    """Check equality of integer floors after optionally adding an offset."""
    power = 10**places
    a = (lo*power + offset)//1
    b = (hi*power + offset)//1
    check(a == b and a >= 0, (lo,hi,places))
    return f"{a//power}.{a%power:0{places}d}"


def points(intervals, first, last, hscale, vscale):
    src = []
    for j in range(first, last+1):
        lo, hi = intervals[j]
        x = hscale*(j-first)
        hor = scaled(x, x, 5, F(1,2))
        ver = scaled(vscale*(lo-1), vscale*(hi-1), 5, F(1,2))
        src.append(f"({hor},{ver})")
    return "\n  ".join(" ".join(src[i:i+4]) for i in range(0,len(src),4))


def generate():
    rows = []
    for name in ("pair", "long", "seven", "eight"):
        k, q, Q, B = read_input(read_json(CASES / f"{name}.json"))
        result = read_json(CASES / f"{name}-answer.json")
        r, m = k//2, k*Q
        D = (k-r)*q-m
        # Scan all candidates, without using stationary points or binary search.
        obj = []
        for j in range(upper_index(Q)+1):
            a, b = norm_box(1, j, q-j-1, B, bits=68)
            factor = B**j / UNIT
            obj.append((factor*a, factor*b))
        best = min(range(len(obj)), key=lambda j: obj[j][1])
        low, high = obj[best]
        check(all(high < other[0] for i,other in enumerate(obj) if i != best), name)
        check(result["j"] == best and result["B"] == [B.numerator, B.denominator], name)
        lo = B**D * low**r
        hi = B**D * high**r
        value = scaled(lo, hi, 10)
        check(int(value.replace(".","")) == result["ratio_floor"], name)
        rows.append(f" {k*q} & {k} & {q} & {Q} & $"+str(B)+f"$ & {best} & $"+value+r"$ \\")
        print(name, "candidates", len(obj), "index", best, "ratio", value, flush=True)
        if name == "long":
            left = points(obj, 0, 64, F(27,320), F(18,25))
            right = points(obj, 7, 16, F(3,5), F(72,5))
    return (r"\newcommand{\exampleRows}{%" + "\n" + "\n".join(rows) + "\n}\n" +
            r"\newcommand{\fullPlot}{%" + "\n  " + left + "%\n}\n" +
            r"\newcommand{\detailPlot}{%" + "\n  " + right + "%\n}\n")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    text = generate()
    if args.write:
        DATA.write_text(text, encoding="utf-8")
    check(text == DATA.read_text(encoding="utf-8"), "data.tex differs")
    print("Checked table and both plotted series.")
