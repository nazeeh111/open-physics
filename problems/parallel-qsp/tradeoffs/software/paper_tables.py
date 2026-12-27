"""Reconstruct the eleven printed numerical tables from the certified CSVs.

The decimal source columns have already been rounded outwards. The first
table shows a selected range *bound* rounded to nearest for readability.
Confidence endpoints are rounded outwards a second time. Run report.py,
rounds.py and matching_study.py first to check the CSVs themselves.
"""
from collections import Counter
from csv import DictReader
from decimal import Decimal as D, ROUND_FLOOR, ROUND_CEILING
from pathlib import Path
import argparse

BASE = Path(__file__).resolve().parents[1]
PAPER = BASE.parent if BASE.name == "anc" else BASE / "paper"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def read(name):
    with (BASE / name).open(encoding="utf8", newline="") as source:
        return list(DictReader(source))


def show(x, digits):
    return format(D(x), f".{digits}f")


def display_range(row, digits):
    if row is None:
        need(digits is None, "missing range row")
        return "---"
    value = D(row["algebraic_A_hi"])
    if digits == -1:
        return "$" + show(value / 10**7, 2) + r"\cdot10^7$"
    return show(value, digits)


def row(*values):
    return " & ".join(str(value) for value in values) + r"\\"


def tables():
    data = read("results/costs.csv")
    cert = {(r["case"], r["method"]): r for r in data}
    obs = {(r["case"], r["method"], r["spectrum"]): r
           for r in read("results/states.csv")}
    need(len(cert) == len(data) == 111 and len(obs) == 63, "study size")
    need(len(set(k[0] for k in cert)) == 26, "case count")
    need(sum(bool(r["chosen"]) and r["method"] != "effects" for r in data) == 53,
         "direct run count")
    exhausted = [r for r in data if r["partitions"]]
    need(len(exhausted) == 26 and all(r["proven_optimal"] == "True" for r in exhausted)
         and sum(int(r["partitions"]) for r in exhausted) == 1571, "exhaustive runs")
    need(Counter(r["cheng_status"] for r in data if r["method"] == "exact")
         == {"odd-real": 10, "matched": 9, "unmatched": 6}, "notebook outcomes")
    need(show(cert["complex-2-4", "exact"]["proposal_cheng_A_hi"], 2) == "929.72",
         "notebook range")
    implemented = [r for r in data if r["circuit_residual_hi"]]
    need(len(implemented) == 21 and all(D(r["circuit_residual_hi"]) +
         D(r["rounding_hi"] or "0") < D("1e-9") for r in implemented), "gate precision")
    need([r["case"] for r in data if not r["shots"]] == ["entropy-3-2"]*6,
         "infeasible counts")
    need(cert["entropy-3-8", "appendix"]["depth_bound"] == "9", "baseline depth")
    need(show(cert["edge-2-4", "carrier"]["normalized_K2_hi"], 3) == "1.457",
         "normalized carrier")
    for case, value in [("edge-2-4","25.62890625"), ("slack-2-5","11.390625"),
                        ("slack-2-7","2.25")]:
        r = cert[case, "exact"]
        need(D(r["normalized_K2_lo"]) <= D(value) <= D(r["normalized_K2_hi"]), case)
    need(int(cert["edge-4-8","carrier"]["shots"]) < int(cert["edge-4-8","mesh"]["shots"]),
         "carrier and mesh budget")
    pair = read("matching/costs.csv")
    need(len(pair) == 7 and all(D(r["ratio_squared"]) <= 1+D("1e-8") for r in pair),
         "pairing optimality")
    for r, expected in zip(pair[:4], ["0.98118","0.89912","0.83734","0.80401"], strict=True):
        for edge in ["lo","hi"]:
            need(show(D(r["over_diagonal_squared_"+edge]).sqrt(), 5) == expected,
                 "pairing ratio")
    extra = read("extra/costs.csv")[0]
    need(extra["case"] == "width-8-6" and extra["active"] == "4"
         and show(extra["best"], 2) == "3204.66" and show(extra["determinant"], 2)
         == "640533.15" and show(D(extra["before"])/10**6, 2) == "8.69", "packing")
    ranges, moments, confidence = [], [], []
    choices = ("exact", "carrier", "effects", "squares", "appendix")
    labels = {}
    for case, label, digits in [
        ("edge-2-4", "Endpoint", [3,3,3,3,None]),
        ("edge-4-8", "Endpoint", [2,2,5,3,None]),
        ("edge-6-8", "Endpoint", [2,2,5,3,None]),
        ("edge-2-32", "Endpoint", [3,3,5,3,None]),
        ("wave-2-4", "Wave", [3,3,0,0,0]),
        ("wave-8-1", "Wave", [-1,-1,3,0,0]),
        ("complex-2-4", "Two quadratures", [3,3,3,3,None]),
        ("entropy-3-8", "Entropy", [3,3,3,3,2]),
        ("entropy-3-16", "Entropy", [4,None,3,3,2]),
        ("thermal-2-4", "Thermal", [3,3,3,3,None]),
        ("thermal-2-10", "Thermal", [3,3,3,3,None]),
        ("power", "Power", [0,None,3,3,2]),
    ]:
        i = cert[case, "exact"]
        title = label + " $(" + i["k"] + "," + i["q"] + ")$"
        labels[case] = title
        cells = [display_range(cert.get((case, method)), d)
                 for method, d in zip(choices, digits, strict=True)]
        ranges.append(row(title, *cells))
    for case, digits in [("edge-2-4",5), ("entropy-3-8",2), ("thermal-2-4",5)]:
        if moments:
            moments.append(r"\addlinespace")
        for method, name in zip(choices[:3], ["Direct","Carrier","All outcomes"], strict=True):
            r = cert[case,method]
            state = obs[case, method, "mixed"]
            variance = show(state["variance_hi"], digits)
            need(show(state["variance_lo"], digits) == variance, "ambiguous variance")
            moments.append(row(labels[case] if method == "exact" else "", name,
                               r["depth_bound"], f"{int(r['shots']):,}", variance))
    ci = read("statistics/confidence.csv")
    need(len(ci) == 8 and all(r["covered"] == "True" for r in ci), "simulations")
    for r, name in zip(ci, ["Near pure","","","","","$(29,2,1)/32$","$(1,1,1)/3$","Pure"],
                       strict=True):
        low = D(r["confidence_lo"]).quantize(D("0.00001"), rounding=ROUND_FLOOR)
        high = D(r["confidence_hi"]).quantize(D("0.00001"), rounding=ROUND_CEILING)
        need(low <= D(r["true_lo"]) <= D(r["true_hi"]) <= high, "interval containment")
        truth = show(r["true_lo"], 5)
        if truth == "0.00000":
            truth = "$"+show(D(r["true_lo"])*10**9, 2)+r"\cdot10^{-9}$"
        elif truth == "1.00000":
            truth = "1"
        count = int(r["rounds"])
        need(count == 10**6 * (1 + 2*int(r["k"])), "batch counts")
        confidence.append(row(name, r["k"], r["q"], truth, f"$[{low},{high}]$", count//10**6))
    plans = read("planning/budgets.csv")
    verified = {(r["case"],r["method"]):r for r in plans}
    need(len(plans) == len(verified) == 21, "planner study size")
    planner = []
    for case, methods in [("edge-2-4", ["exact","carrier","effects"]),
                          ("edge-4-8", ["exact","carrier","effects"]),
                          ("wave-8-1", ["effects"]), ("complex-3-3", ["effects"]),
                          ("entropy-3-8", ["exact","carrier","effects"])]:
        for j, method in enumerate(methods):
            title = labels.get(case, "Two quadratures $(3,3)$")
            r = verified[case, method]
            strategy = {"exact":"Direct", "carrier":"Carrier", "effects":"All outcomes"}[method]
            planner.append(row("" if j else title, strategy, f"{int(r['range_shots']):,}",
                               f"{int(r['shots']):,}"))
    signs = {r["case"]:r for r in read("statistics/signs.csv")}
    need(len(signs) == 8 and all(r["covered"] == "True" for r in signs.values())
         and show(signs["edge-32-1"]["width"], 4) == "0.0451" and
         show(signs["edge-32-8"]["width"], 4) == "0.4443", "sign examples")
    covers = {r["case"]:r for r in read("covers/costs.csv")}
    need(len(covers) == 24 and all(c["optimal"] == "True" for c in covers.values()), "cover grid")
    lines = []
    for k in list(range(2,17))+[24]:
        c = covers[f"cheb-{k}-3"]
        if k <= 10 or k == 12:
            need(c["composition_selected"] == "True", "composition optimum")
        else:
            need(D(c["over_composition_hi"]) < 1, "strict composition improvement")
    w = covers["cheb-24-3"]
    need(int(w["partitions"]) > 2*10**61 and w["remaining"] == "909"
         and w["pair_nodes"] == "55" and show(D(w["upper"])/D(w["price_bound"]),4) == "1.1152",
         "24-cubic proof")
    for case in ([f"cheb-{k}-3" for k in [10,11,12,13,14,15,16,24]]
                 + ["cheb-6-4","cheb-8-4","comb-12-3","ent-12-3","therm-8-3"]):
        c = covers[case]
        kind = case.split("-")[0]
        label = {"cheb":"Wave","comb":"Quadratures","ent":"Entropy","therm":"Taylor"}[kind]
        name = "over_composition" if kind=="cheb" else "over_start"
        ratio = show(c[name+"_hi"], 6)
        need(show(c[name+"_lo"], 6) == ratio, "ambiguous cover ratio")
        lines.append(row(label, "$("+c["k"]+","+c["q"]+")$", ratio,
                         f"{int(c['tuples']):,}", f"{int(c['remaining']):,}", c["pair_nodes"], c["nodes"]))
    ties = {r["case"]:r for r in read("covers/ties.csv")}
    multiple = {"cheb-14-3":9, "cheb-16-3":225, "therm-8-3":568142920800}
    need(ties.keys() == covers.keys() and
         all(int(t["optimal_partitions"]) == multiple.get(n,1) for n,t in ties.items()),
         "number of optimal covers")
    rel = read("relative/costs.csv")
    need(len(rel) == 13 and sum(t["optimal"]=="True" for t in rel)==9 and
         sum(int(t["trials"]) for t in rel)==192 and
         sum(t["multiplier_floor"]=="True" for t in rel)==5 and
         sum(t["scaled_floor"]=="True" for t in rel)==7, "relative totals")
    methods = {"opposite endpoints":"Quartic", "shared endpoint":"Common peak",
               "forced factors":"Saturation", "upper bound only":"---"}
    reltable = [row(t["D"], t["k"], t["q"], show(t["exact"],6),
                    show(t["before_adjust"],6), show(t["upper"],6), methods[t["reason"]])
                for t in rel]
    marked = read("angular/marked.csv")
    need(len(marked) == 8, "marked examples")
    def three(value):
        return format(D(value).quantize(D("0.001"), rounding=ROUND_CEILING), ".3f")
    examples = [row(t["k"], t["q"], three(t["span"]), three(t["cyclic_hi"]),
                    three(t["snake_hi"]), three(t["angles_hi"])) for t in marked]
    def up(x, places):
        return format(D(x).quantize(D(1).scaleb(-places),rounding=ROUND_CEILING),
                      f".{places}f")
    trees = read("counts/trees/study.csv")
    names = {"complex":"Quadratures","edge":"Endpoint","thermal":"Thermal",
             "wave":"Wave","width":"Wave"}
    countcases = []
    for r in trees:
        label = names[r["case"].split("-")[0]]+" "+r["variant"]
        countcases.append(row(label,r["q"],f"{int(r['partitions']):,}",
                  r["one_prices"],r["halfplain_prices"],r["half_prices"],r["mixed"]))
    need(len(trees)==7 and sum(int(r["half_prices"])<int(r["halfplain_prices"])
                             for r in trees)==5, "count comparisons")

    peak = read("counts/peak/study.csv")
    captest = []
    for r in peak:
        cells=[]
        for q in "1234":
            x = show(r["lower"+q],5)
            need(x==show(r["upper"+q],5),"uncertain Gaussian scale")
            cells.append(x)
        captest.append(row(r["m"],up(r["relative"],6),"$10^{"+r["power"]+"}$",*cells))
    need([int(r["m"]) for r in peak]==list(range(12,73,12)),"Gaussian caps")

    small,large = read("counts/gaussian.csv"),read("counts/large.csv")
    need(small[-1]==large[-1] and large[0]["q"]=="127","Gaussian walk grid")
    from gauss_budget import upper as budget, A as amplitude
    from check import load
    best = budget(load(BASE/"counts"/"budget.json"))
    optimum = dict(q="Quartic",used=D(amplitude.numerator)/amplitude.denominator,
                   depth=best["calls"],**best)
    gatecases = []
    for r in small[:-1]+large+[optimum]:
        label = ("$q="+r["q"]+"$" if r["q"].isdigit() else r["q"])
        bias = D(r["model_bias"])+D(r.get("walk_bias",r.get("circuit_bias")))
        gatecases.append(row(label,up(r["used"],6),up(bias,7),r["depth"],r["calls"],
                             f"{int(r['shots']):,}" if r["shots"] else "---",
                             f"{int(r['queries']):,}" if r["queries"] else "---"))
    width = read("counts/width/study.csv")
    need(len(width)==38,"width experiments")
    widths=[]
    for m in [12,24,36,48,60,72,96,120]:
        trial = {int(r["k"]):r for r in width if int(r["m"])==m}
        k = min(i for i,r in trial.items() if D(r["achieved_high"])<=D("1.01"))
        need(k>m//3 and D(trial[k-1]["lower"])>D("1.01"),"minimum width")
        def below(v):
            return format(D(v).quantize(D("0.000001"),rounding=ROUND_FLOOR),".6f")
        widths.append(row(2*m,m//3,k,below(trial[m//3]["lower"]),
                          below(trial[k-1]["lower"]),up(trial[k]["achieved_high"],6)))
    flat = read("counts/flat/study.csv")
    need(len(flat)==20 and sum(int(r["cap_two_excluded"]) for r in flat)==11,
         "flat filters")
    demo = next(r for r in flat if r["tau"]=="1" and r["m"]=="24")
    need((demo["error_upper"],demo["quotient_upper"],demo["cap_two_lower"])==
         ("5.38e-31","1.89e-28","8.18e-26"),"flat example")
    compare = [r for r in read("counts/precision/study.csv")
               if r["m"]=="24" and r["method"]=="shift"]
    need(len(compare)==4 and all(D(r["cubic_lower"])>D("1.16") and
                                D(r["error_upper"])<D("1e-27") for r in compare),
         "comparison at eight slots")
    return {"widths":widths,"counts":countcases,"captest":captest,"gatesgauss":gatecases,
            "angles":examples, "relative":reltable, "ranges":ranges, "moments":moments, "planner":planner, "confidence":confidence,
            "cover":lines}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="update the eleven table bodies")
    args = ap.parse_args()
    expected = tables()
    for label, lines in expected.items():
        if label=="widths":
            src = PAPER/"finitefilters.tex"
        elif label in ("counts","captest","gatesgauss"):
            src = PAPER/"countcases.tex"
        else:
            src = PAPER/("relbench.tex" if label=="relative" else "experiments.tex")
        data = src.read_text()
        marker = r"\label{tab:"+label+"}"
        need(data.count(marker) == 1, "unique table "+label)
        start = data.index("\\midrule\n", data.index(marker)) + len("\\midrule\n")
        end = data.index("\\bottomrule\n", start)
        need("\\end{table}" not in data[start:end], "malformed table")
        data = data[:start] + "\n".join(lines) + "\n" + data[end:]
        if args.write:
            src.write_text(data)
        need(src.read_text() == data, "printed tables differ from replay")
    print("Paper tables matched", {k:sum(s.endswith(r"\\") for s in v)
                                    for k,v in expected.items()})


if __name__ == "__main__":
    main()
