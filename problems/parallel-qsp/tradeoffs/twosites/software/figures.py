"""Regenerate the two vector curves for Figure 1 from certified endpoints.

The chart is illustrative. The separate proof programs certify the values.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from math import acos, cos, pi
from pathlib import Path


def check(yes, description):
    if not yes:
        raise ValueError(description)


def render():
    base = Path(__file__).resolve().parent.parent
    obj = json.loads((base/"lean/examples.json").read_text())
    record, = [v for v in obj["saturated_envelopes"] if v["slots"] == 10]
    rows = record["candidates"]
    check(record["cap"] == 4 and [v["r"] for v in rows] == [1, 2, 3, 4, 5], "rows")
    check(record["maximizing_minority_count"] == 4, "maximizer")
    values = [sum(map(Q, v["cost_interval"]))/2 for v in rows]
    low, high, den = rows[3]["root_bracket"]
    z = (low+high)/(2*den)
    alpha, beta = z**36, z**4
    r, s = alpha/(1+alpha), 1/(1+beta)
    peak = r+(s-r)/10

    def response(t):
        return abs((1+alpha)*t-alpha)**4*abs(1-(1+beta)*t)**36/z**144

    check(all(abs(response(t)-1) < 1e-10 for t in (0, peak, 1)), "three peaks")
    check(abs(response(r))+abs(response(s)) < 1e-10, "roots")
    out = []
    for i, t in enumerate([r, peak, s]):
        out.append("\\def\\pt"+["Left", "Top", "Right"][i]+"{"
                   + f"{acos(1-2*t)/pi:.7f}"+"}")
    out.append("\\def\\siteCurve{%")
    for j in range(401):
        t = (1-cos(pi*j/400))/2
        out.append(f"({j/400:.4f},{response(t):.7f})%")
    out.append("}")
    for name, series in (("Cost", [x/max(values) for x in values]),
                         ("Loss", [Q(x["loss"], 100) for x in rows])):
        out.append("\\def\\site"+name+"{%")
        for i, v in enumerate(series, 1):
            out.append(f"({i},{float(v):.7f})%")
        out.append("}")
    for row, digits in zip(rows, [172353968, 3366362134, 19915488592, 45346408409, 44850284390],
                           strict=True):
        a, b = map(Q, row["cost_interval"])
        check(digits <= a*10**6 <= b*10**6 <= digits+1, "printed decimal")
    return "\n".join(out)+"\n"


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--emit", action="store_true")
    args = ap.parse_args()
    text = render()
    if args.emit:
        print(text, end="")
    else:
        folder = Path(__file__).resolve().parent.parent
        if folder.name == "anc":
            folder = folder.parent
        check((folder/"plot-data.tex").read_text() == text, "plot mismatch")
        print("Matched five table rows, two series and 401 profile coordinates.")
