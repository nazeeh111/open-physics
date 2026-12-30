"""Check all printed table entries against the certificate data."""

import json
import re
from fractions import Fraction as Q
from pathlib import Path

m = Path(__file__).resolve().parent.parent
tex = m.parent if m.name == "anc" else m


def need(x, msg):
    if not x:
        raise ValueError(msg)


def data(name):
    return json.loads((m / "cases" / name).read_text(encoding="utf8"))


def fig(name):
    return (tex / (name + ".tex")).read_text(encoding="utf8")


examples = data("examples.json")
ties = data("ties.json")
rates = examples["degree_23"]
budget = fig("filter-figure").split(r"\foreach \x/\y in {")[1].split("}{")[0].split(",")
need(len(budget) == 12, len(budget))
for i, point in enumerate(budget):
    pos, v = point.split("/")
    n = rates[str(i + 12)]["trials"]
    need(int(pos) == i and Q(v) * 10**6 == n, (pos, v, n))
readme = (m / "README.md").read_text(encoding="utf8")
samples = fig("example").split(r"\midrule")[1].split(r"\bottomrule")[0].strip().splitlines()
need(len(samples) == 4, samples)
for sample in samples:
    q, v, n, c = sample.strip().removesuffix(r"\\").replace(r"\,", "").split("&")
    rate = rates[q.strip()]
    row_md = f"| {q.strip()} | {v.strip()} | {int(n):,} | {int(c):,} |"
    need(row_md in readme, row_md)
    need(int(c) == rate["copies"] == 2 * int(n) == 2 * rate["trials"], sample)
    need(
        Q(v.strip()) * 10**5 == rate["K_times_100000"]
        and abs(Q(v.strip()) - Q(rate["K"])) < Q(1, 200000),
        sample,
    )
height = Q(fig("filter-figure").split(r"\fill[pInk] (21/23,")[1].split(")")[0])
need(abs(height - 1 / Q(rates["12"]["K"])) < Q(1, 2_000_000), height)
print("All 12 trial heights, 4 budget rows and the product peak match certified data.")
e = examples["degree_72"]
rows = fig("universal").split(r"\midrule")[1].split(r"\bottomrule")[0].strip().splitlines()
need(len(rows) == 3, rows)
for row in rows:
    k, p, t, r, c = row.strip().removesuffix(r"\\").replace("$", "").split("&")
    k = k.strip()
    vals = e[k]
    need(Q(c) == Q(vals["E"]), c)
    actual = {tuple(row[1:]): row[0] for row in vals["certificate"]["rows"]}
    expected = {u: int(n) for u, n in zip(((8, 3), (7, 3), (5, 2)), (p, t, r)) if int(n)}
    need(expected == actual, (expected, actual))
pts = fig("universal").split(r"\foreach \x/\y in {4/3.8,")[1].split("}{")[0].split(",")
for k, xy in enumerate(["4/3.8"] + pts, 8):
    x, y = map(Q, xy.split("/"))
    need(x == 4 + Q(4, 5) * (k - 8), xy)
    need(abs(y - (1 + Q(7, 5) * Q(e[str(k)]["E"]))) <= Q(1, 2 * 10**5), xy)
print("All three allocation triples and six plotted discrepancy minima match.")
lines = fig("finite").split(r"\midrule")[1].split(r"\bottomrule")[0].strip().splitlines()
need(len(lines) == 5, lines)
for row in lines:
    s = row.strip().removesuffix(r"\\").replace("$", "").split("&")
    r = s[0].strip()
    r = 10 ** int(r[4:-1]) if r.startswith("10^") else int(r)
    (record,) = [
        u for u in ties if u["r"] == r and u["n"] == 10**72 and u["method"] == "balanced"
    ]
    need(int(s[1]) == record["split"][0][1], row)
    for j0, key in enumerate(("normalized_probe", "normalized_optimum"), 2):
        ends = [Q(z) for z in record[key][1:-1].split(",")]
        need(all(abs(t - Q(s[j0])) < Q(1, 200_000) for t in ends), (row, key, ends))
print("All optimal integer j and both rounded columns agree for the five displayed rows.")
paper = " ".join(p.read_text(encoding="utf8") for p in tex.glob("*.tex"))
refs = set(re.findall(r"\\bibitem\{(.*?)\}", paper))
cite = set(
    x for keys in re.findall(r"\\cite(?:\[[^\]]*\])?\{(.*?)\}", paper) for x in keys.split(",")
)
need(refs == cite, (refs, cite))
print(f"All {len(refs)} bibliography entries are cited.")
