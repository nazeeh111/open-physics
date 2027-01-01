"""Regenerate the fixed-ordinate section and check each active row on every interval."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import json

BASE = Path(__file__).resolve().parent
RAW = BASE / "algebra"
SITE = json.loads((RAW / "switch-case.json").read_text())
REC = json.loads((RAW / "records/switch-case.json").read_text())


def require(b, msg):
    if not b:
        raise ValueError(msg)


require(all(n == 1 for a, h, n in SITE["types"]), "expected distinct sites")
sites = [(F(a), F(h)) for a, h, n in SITE["types"]]
target = REC["witness"]
y = F(target["y"])
group = set(target["group"])
require(group == {0, 2, 3} and target["quota"] == 1, "changed group")
nominal = F(REC["full_squared_norm"][0])
left = (1, 2)
right = (1, 3)
pairs = [p for p in combinations(range(5), 2) if not group.issuperset(p)]


def intervals(pair, a, b):
    lower = upper = F(1)
    for i, (x0, h) in enumerate(sites):
        lo, hi = (a, b) if i in pair else (y, y)
        lower *= max(F(0), lo - x0, x0 - hi)**2 + h
        upper *= max((lo - x0)**2, (hi - x0)**2) + h
    return lower / nominal, upper / nominal


def price(pair, t):
    return intervals(pair, t, t)[0]


def monotone(pair, a, b, sign):
    lo = 0
    for i in pair:
        x0, h = sites[i]
        den = [z*z+h for z in (a-x0, b-x0)]
        if a <= x0 <= b:
            den.append(h)
        lo += min(sign * z / d for z in (a-x0, b-x0) for d in den)
    return lo > 0

def diagram():
    a, b = F(-34, 100), F(-26, 100)
    crossing = -(13+120*y)/(120+256*y)
    require(a < crossing < b and price(left, crossing) == price(right, crossing),
            "switch substitution")
    steps = 160
    part = sorted({a + (b-a)*k/steps for k in range(steps+1)} | {crossing})
    for lo, hi in zip(part, part[1:]):
        require(monotone(left, lo, hi, 1) and monotone(right, lo, hi, -1),
                "row monotonicity")
        active = left if hi <= crossing else right
        limit = intervals(active, lo, hi)[1]
        for p in pairs:
            if p not in (left, right):
                require(intervals(p, lo, hi)[0] > limit, "extra row")

    # Only the drawn coordinates are rounded. Values on the y-axis
    # are in amplitude units. The certified bracket supplies H.
    def position(pair, x):
        p = price(pair, x)
        root = F(isqrt((10**18*p.numerator)//p.denominator), 10**9)
        return "(%.5f,%.5f)" % (float(135*(x-a)), float(10*(root-F(4, 5))))

    lines = [
        r"\begin{figure}[ht]",
        r"\centering",
        r"\begin{tikzpicture}[pFigure]",
        r"\node[anchor=west,pHeader] at (0,5.68) {Two rows exchange the smaller price};",
        r"\foreach \k in {0,1,2,3,4,5}{\draw[pGuide] (0,\k)--(10.8,\k);}",
        r"\foreach \x/\t in {0/{-0.34},2.7/{-0.32},5.4/{-0.30},8.1/{-0.28},10.8/{-0.26}}",
        r"  \node[anchor=north] at (\x,-.11) {$\t$};",
        r"  \foreach \y/\t in {0/0.8,1/0.9,2/1.0,3/1.1,4/1.2,5/1.3}",
        r"  \node[anchor=east] at (-.11,\y) {$\t$};",
        r"\draw[pAxis] (0,5)--(0,0)--(10.8,0);",
        r"\node at (5.4,-.91) {First probe $x$ with second probe $y\simeq0.52674$};",
        r"\node[rotate=90] at (-1.12,2.5) {Amplitude $\sqrt{U_S/H}$};"
    ]
    for pair, style in [(left, "pCurve"), (right, "pDash")]:
        lines.append(r"\draw[" + style + "] plot coordinates {")
        lines.extend(position(pair, t) for t in part)
        lines.append("};")
    lines += [
        r"\node[fill=white,text=pRust] at (2.60,4.36) {Row $\{2,4\}$};",
        r"\node[fill=white,text=pTeal] at (8.95,3.49) {Row $\{2,3\}$};",
        r"\filldraw[fill=pInk,draw=white,line width=.6pt] " +
            position(left, crossing) + " circle (2.9pt);",
        r"\end{tikzpicture}",
        r"\caption{A section through a rational witness, with one-based labels.",
        r"The lower curve gives the first-class minimum in the displayed",
        r"amplitude units on the entire segment. The two curves are",
        r"monotone and the minimum peaks where they meet.}",
        r"\label{fig:switch}",
        r"\end{figure}"]
    print("Checked", len(part)-1, "intervals with crossing near", float(crossing))
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    out = (BASE.parent.parent if BASE.parent.name == "anc" else BASE.parent) / "switch.tex"
    text = diagram()
    if args.write:
        out.write_text(text, encoding="utf-8")
    require(out.read_text(encoding="utf-8") == text, "plot data changed")
