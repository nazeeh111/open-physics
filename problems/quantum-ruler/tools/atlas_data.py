"""Build all atlas views from checked records. No raw neutron data are embedded."""
from fractions import Fraction as Q
from pathlib import Path
from math import lcm
from quantum_ruler import blind, isotope
from quantum_ruler.matching import _ln_interval
import json
import argparse
from quantum_ruler.catalog import dimpy_row, copper_row, C, D
from quantum_ruler.geometry import constants, up
from quantum_ruler.quartet import critical, _gain
from quantum_ruler.plaquettes import direct as four_test
from quantum_ruler.counts import count_report
from quantum_ruler.moments import moment
from quantum_ruler.rungs import compare
from quantum_ruler.spectra import read_json

ROOT = Path(__file__).resolve().parents[1]


def position_rows():
    """The repeat filter uses only sites in the exact six-point projection."""
    rows=isotope.project(isotope.proof()["cases"]["wide"])
    return [dict(points=points,widths=[isotope.shape([points],range(k))["width"]["lower_nm"]
                                      for k in (4,5,6)]) for points in rows]


def blind_constants():
    """Single predeclared angle and risk. Count comparisons use integers in the browser."""
    c=blind._cos(blind.DEFAULT)
    values=blind._amplitudes(c)
    den=lcm(*(v.denominator for v in values))
    rad=2*(6*_ln_interval(Q(2))[1]+_ln_interval(Q(25,16))[1])
    return dict(tan_half_phase=str(blind.DEFAULT),risk="0.01",
                scale=str(den),overlaps=[str(int(v*den)) for v in values],
                radius_squared=[str(rad.numerator),str(rad.denominator)])


def shot_thresholds():
    """Compile the fixed three-batch test into exact integer inequalities."""
    from quantum_ruler import order_counts as oc
    from quantum_ruler.extent import sqrt_ceiling
    from math import isqrt
    source=read_json(ROOT/"examples/order-counts.json")
    out=oc.count_report(source)
    config=tuple(map(Q,(source[key] for key in
        ("tangent","decision_risk","miss_risk","false_positive","operator_error","drift"))))
    meta,scores,unit,cost=oc._design(*config)
    a=oc._scale(Q(meta["decision_risk"]))
    g=oc._scale(Q(meta["guard_tail"]))
    n=out["trials"]
    plan=oc.plan()
    if n!=plan["trials"] or meta!={k:plan[k] for k in meta}:
        raise ArithmeticError("the atlas requires the predeclared shot plan")
    tests=[]
    for name,w,u in scores:
        co=[v/m for v,m in zip(w,n,strict=True)]
        d=lcm(u.denominator,*(v.denominator for v in co))
        radius2=(d*a)**2*sum(v*v/m for v,m in zip(w,n,strict=True))
        need=int(d*u)+isqrt(radius2.numerator//radius2.denominator)+1
        tests.append(dict(name=name,weights=[str(int(d*v)) for v in co],minimum=str(need)))
    co=[1/(unit*j) for j in n[:2]]
    shift=[(cost+sqrt_ceiling(g*g/j,20))/unit for j in n[:2]]
    d=lcm(*(v.denominator for v in co+shift))
    return dict(input=source,tests=tests,unit=str(d),multipliers=[str(int(v*d)) for v in co],
                offsets=[str(int(v*d)) for v in shift])


def warm_inputs():
    """Generate all browser thresholds with the source proof's directed rounding."""
    from quantum_ruler import levels,entropy_paths as ep
    from math import ceil,floor
    v=levels.LEDGER["selenides"]
    translated=[[levels.analyze(Q(v["reported_J_per_mol_K"]),Q(d),Q(p),v["levels"],True)
                 for d in v["debits_J_per_mol_K"]] for p in v["probabilities"]]
    grid=10**18
    def cap(x,above=False):
        return str((ceil if above else floor)(x*grid*ep.R))
    entropy=dict(multiplier=str(grid//10**9),maximum_upper=cap(ep.TWO[1],True),
        maximum_lower=cap(ep.TWO[0]),edge_price_lower=cap(ep.COST[0]),
        matching_price_lower=cap(ep.MATCH_PRICE),path_price_lower=cap(ep.PATH_PRICE))
    return dict(translated=translated,entropy=entropy,
                change=read_json(ROOT/"examples/pair-change.json"),
                levels=read_json(ROOT/"examples/levels.json"))


def field_readings():
    from quantum_ruler import plateau
    # Each displayed point is a separate exact conditional calculation.
    caps = ["0", ".01", ".03", ".05", ".10", ".15", ".16", ".161", ".20", ".25"]
    costs = ["0", ".1", ".5", "1", "1.5"]
    items = []
    for group in range(3):
        inp = plateau.example()
        if group:
            inp["leg_transverse_lower_K"] = "0"
        if group == 2:
            inp["rung_energy"] = "arbitrary-label-function"
        items.append([[plateau.evaluate(Q("9.15675072"), Q(m), Q(inp["leg_norm_upper_K"]),
                                        Q(inp["leg_transverse_lower_K"]), Q(d), Q(".12"),
                                        group == 2, True) for m in caps] for d in costs])
    return dict(caps=caps, costs=costs, items=items)


def trial_readings():
    from quantum_ruler import interval, mode
    trials = []
    for kind, variations in (
            (interval, [dict(xx_lower=v) for v in (".34870", ".34874", ".348745", ".34875",
                                                   ".348752", ".348754", ".348756", ".34876")]),
            (mode, [dict(misses=k) for k in (0, 1, 2, 3, 4, 5, 10, 20)])):
        out = []
        for change in variations:
            data = dict(kind.example(), **change)
            r = kind.report(data)
            out.append(dict(input=data, status=r["status"], target=r.get("target"),
                            plan={k: v for k, v in r.get("proof", {}).items() if k != "edge_bounds"},
                            compatibility=r.get("compatibility"),
                            negative_probability_upper=r.get("negative_probability_upper")))
        trials.append(out)
    return trials


def interval_data(ref):
    # A JSON reader that uses binary64 must never round a proof length.
    for r in ref["ising"]["model_results"]:
        for k in ("through", "biseparable_from", "blocks_suffice"):
            if r[k] is not None:
                r[k] = str(r[k])
        r["cost"]["certified_through"] = r["through"]
    return dict(plateau=field_readings(), trials=trial_readings(),
                shapes=read_json(ROOT/"examples"/"shapes.json"))


def generate():
    ref = read_json(ROOT/"reports/atlas.json")
    grid = list(range(70,101,10))+list(range(125,301,25))+list(range(350,3001,50))
    views = []
    for dm,other in [("0","0"),(".026","0"),(".026",".0045"),(".026",".010")]:
        rows = []
        for m in grid:
            r = dimpy_row(Q(m,1000),Q(dm),Q(other))
            rows.append([m,r["rectangle_columns"],r["rung_fraction_lower"],
                         r["nominal_span_nm"],r["depth_lower"],r["crossing_run_sites"],
                         r["rectangle_fraction_lower"],r["energy_excess_upper"],
                         r["pair_marginals"]["mean_rung_concurrence_lower"],
                         r["pair_marginals"]["mean_leg_concurrence_lower"],
                         r["window_fractions"]["64"]])
        views.append(dict(dm=dm,other=other,rows=rows))
    for key,i in (("ideal",0),("illustrative",2)):
        for row in ref["dimpy"][key]:
            grid_row = views[i]["rows"][grid.index(int(Q(row["temperature_K"])*1000))]
            if (row["rectangle_columns"],row["depth_lower"]) != (grid_row[1],grid_row[4]):
                raise ArithmeticError("display data disagree")
    orbital_inclusive=[
        [moment(Q(item["reported_bound"]),item["response"],strict=False,
                retain=Q(row["retain"]),tail=Q(row["tail"]),debit=Q(row["debit"]))
         for item in row["bounds"]]
        for row in ref["sr2cuo3"]["rows"]]
    # A rational monotone inverse-temperature grid. The two vertical
    # thresholds are labelled by exact formulas and never rounded to decide.
    sweep=[compare(4,Q(300+i,300)) for i in range(91)]
    lo,hi=critical()
    powers=lambda x:up(x,18).replace("0.","")
    root=dict(tUpper=powers(hi),gainUpper=powers(_gain(lo)[1]))
    return dict(reference=ref,research=interval_data(ref),warmInputs=warm_inputs(),ladder=views,certificate=constants(),root=root,
                tuples=position_rows(),blind_constants=blind_constants(),shots=shot_thresholds(),
                tags=read_json(ROOT/"reports"/"tags.json"),
                sweep=read_json(ROOT/"reports"/"sweep.json"),
                pulse=read_json(ROOT/"reports"/"pulse.json"),
                swaps=sweep,
                orbital_inclusive=orbital_inclusive,
                finite_probe=read_json(ROOT/"reports"/"window.json"),
                twins=read_json(ROOT/"reports"/"twins.json"),
                local_four=four_test(Q('0')),
                cut_scan=[[copper_row(Q(c["absolute_error_cap"]),Q(i,20)) for i in range(10,21)]
                          for c in ref["copper"]],
                counted=count_report(read_json(ROOT/"examples/counts.json")))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    file=ROOT/"atlas"/"records.js"
    data="const RECORDS="+json.dumps(generate(),separators=(",",":"),ensure_ascii=False)+";\n"
    if args.write:
        file.write_text(data)
    elif data != file.read_text():
        raise ArithmeticError("out-of-date atlas data")
    print("Atlas data",len(data),"characters")
