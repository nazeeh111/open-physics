"""Replay the local sampling construction against existing two-bin certificates.

Only the disk list is used to generate a proposal. A saved proof supplies
the baseline windows and, if justified, the optimum. The independent
standard-library verifier still checks all the continuous-domain bounds.
"""
import argparse
import json
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import prod, factorial
from pathlib import Path

from cells import (proposals, configurations, partition, score, extend, sites,
                   probes, dist2, improve, check_selected_filters)
from check import insist, load, verify, root_list, polynomial, endpoint_maxima
from negative import reject
from instances import cases, witness
from poly import save
from report import BASE, as_csv, decimal, shots, LOG40

ROOT = BASE.parent/"cells"


def objective(z, grid, left, right, t):
    return sum(prod(((z[i][0]-x)**2+(z[i][1]-y)**2)**t for i in row)
               for x,y in grid for row in (left,right))


def elementary():
    count = seen = 0
    # Compare the conditional rule with an unconditional sum over all
    # choices, including ties of the projected coordinates and odd cells.
    for n in (2,4,6,8,10,12):
        z = [(i//3-1,1+i%3) for i in range(n)]
        grid = [(-2,-1), (0,0), (1,-4), (3,0)]
        for b, s in [(2,False),(3,False),(3,True),(4,False),(6,False)]:
            cells = list(partition(list(range(n)),b,s))
            choices = [list(configurations(z,*c)) for c in cells]
            for options, (row,sign) in zip(choices,cells):
                for m,a,v in options:
                    insist(m > 0 and len(a)-len(v)==sign and sorted(a+v)==row,
                           "misaligned subsets")
            for t in (1,2):
                bins, mean, final = score(z,grid,cells,t)
                weight = subtotal = 0
                for blocks in product(*choices):
                    m = prod(k[0] for k in blocks)
                    left = sum((k[1] for k in blocks),())
                    right = sum((k[2] for k in blocks),())
                    subtotal += m*objective(z,grid,left,right,t)
                    weight += m
                    seen += 1
                insist(mean*weight == subtotal and
                       objective(z,grid,*bins,t)==final <= mean, "conditional expectation")
                count += 1
    reject(lambda: score(z,grid,[([0,1],0)]), "cover")
    reject(lambda: score(z,grid,[(list(range(12)),1)]), "cover")
    reject(lambda: list(configurations(z,[0],0)), "sign")
    print(count, "conditional decisions,", seen, "enumerated products",flush=True)


def restore(old, patch):
    """An implementation is present exactly when the selected allocation changes."""
    insist(set(patch) in ({"choice","bins","norms"},{"choice","bins","norms","compiled"})
           and not any(set(patch[key])&set(old[key]) for key in ("bins","norms")),
           "invalid extension")
    insist(("compiled" in patch) == (patch["choice"]!=old["choice"]),
           "wrong implementation presence")
    new = dict(old,**patch)
    for key in ("bins","norms"):
        new[key] = {**old[key],**patch[key]}
    if "compiled" in patch:
        insist(patch["choice"] in patch["bins"], "existing label changed")
        f = polynomial(old["polynomial"])
        check_selected_filters(f,root_list(f,old["roots"]),new)
    return new


def replay(case,variant,inp,old,new):
    q = inp["q"]
    a = polynomial(old["polynomial"],4*q)
    pts = root_list(a,old["roots"])
    before, after = verify(inp,old), verify(inp,new)
    insist(new["polynomial"]==old["polynomial"] and new["roots"]==old["roots"] and
           new["variant"]==old["variant"]==variant and
           before["amplitude"][1]>=after["amplitude"][1],"response or scale changed")
    trial = proposals(pts)
    insist(set(new["bins"]) == set(old["bins"])|set(trial) and
           all(new["bins"][k]==v for k,v in {**old["bins"],**trial}.items()),
           "baseline or local assignment changed")
    proxy = {k: after["alternatives"][k] for k in trial}
    scale,z = sites(pts)
    grid = probes(q,scale)
    def price(rows):
        return prod(max(prod(dist2(z[i],x) for i in row) for x in grid) for row in rows)
    raw = next(iter(trial))
    level = price(trial[raw])
    polished = price(trial["cells-swap"])
    insist(polished <= level, "exchange regression")
    first, second = proxy[raw], proxy["cells-swap"]
    lo,hi = min(u[0] for u in proxy.values()), min(u[1] for u in proxy.values())
    prior = before["amplitude"]
    opt = before.get("optimal",False)
    if opt:
        # With distinct labels a small instance may have a tied optimum.
        # Identity of index sets, up to copies of the same object, suffices.
        tags = [(j,i) for j,r in enumerate(old["roots"]) for i,(_,y,_) in enumerate(r["upper"])
                for _ in range(r["multiplicity"] if y else r["multiplicity"]//2)]
        def sig(rows):
            return sorted(sorted(tags[i] for i in row) for row in rows)
        optimum = sig(old["bins"][before["choice"]])
        hit = any(sig(row)==optimum for row in trial.values())
        if not hit:
            ends = [endpoint_maxima(pts,r) for r in trial[raw]]
            insist(1 in ends[0] & ends[1] and before["amplitude"]==(1,1),
                   "missing common endpoint for tied optimum")
    else:
        hit = ""
    if (case,variant) == ("thermal-2-10","exact"):
        for pair in (old["bins"][old["choice"]],trial[raw]):
            insist(all(1 in endpoint_maxima(pts,ids) for ids in pair),
                   "lost additional common peak")
    if (case,variant) == ("thermal-2-10","mesh"):
        starts = proposals(pts,all_seeds=True)
        row, _, count = improve(z,grid,starts[raw])
        insist(raw=="cells-6-fourth" and row==trial[raw] and count==0, "initial winner moved")
        row, _, count = improve(z,grid,starts["cells-2"])
        insist(row==trial["cells-swap"] and count==1 and starts["cells-2"]!=trial[raw],
               "incorrect origin of the winning swap")
        insist(polished < level and first[1] < second[0] and first[1] < prior[0],
               "thermal grid inversion")
        insist(new["choice"] == raw and after["rounding"]<=Q(1, 1<<44), "gate replay")
    extra = {}
    if case=="edge-2-32":
        # Direct ideal implementation of the rounded polynomial filters.
        # No further synthesis or device errors are charged here.
        insist(sum(LOG40**i/factorial(i) for i in range(24))>40,"log confidence bound")
        def budget(report):
            return shots(report["implemented"],report["bias"]+report["rounding"])
        extra = dict(old_used_hi=decimal(before["implemented"]),
                     old_shots=budget(before),new_shots=budget(after))
        if variant=="exact":
            # The lone -1 object has to share a bin with q-1 objects
            # at 1/m. The other q objects are identical. Compare the
            # only nonzero interior critical value with the value at 1.
            m = 31
            t = Q(m+1,m-1)
            peak = Q(m+1,2*m*q)*(t*Q(q-1,q))**(q-1)
            value = t**(2*q)
            insist(q==32 and a==witness(2,q,m) and peak<1 and
                   all(l<=value<=u for l,u in after["alternatives"].values()),
                   "two-site optimum")
        if variant=="mesh":
            insist(hi<prior[0] and new["choice"]=="cells-swap" and
                   extra["new_shots"]<extra["old_shots"],"mesh change not certified")
    return dict(case=case,variant=variant,k=2,q=q,seed=raw,
                first_lo=decimal(first[0],lower=True),first_hi=decimal(first[1]),
                swap_lo=decimal(second[0],lower=True),swap_hi=decimal(second[1]),
                grid_ratio_hi=decimal(Q(polished,level)),optimum=opt,hit=hit,
                lower=decimal(lo,lower=True),upper=decimal(hi),
                before_lo=decimal(prior[0],lower=True),before_hi=decimal(prior[1]),
                certified="better" if hi<prior[0] else "worse" if prior[1]<lo else "overlap",
                choice=new["choice"],used_hi=decimal(after["implemented"]),**extra)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--generate",action="store_true")
    ap.add_argument("--root",type=Path,default=ROOT)
    ap.add_argument("--results",type=Path,default=BASE)
    ap.add_argument("--large",action="store_true",
                    help="replay only the three q=32 extensions in ROOT/large")
    opts = ap.parse_args()
    if opts.large:
        opts.root = opts.root/"large"
    if opts.generate:
        opts.root.mkdir(parents=True,exist_ok=True)
    elementary()
    rows = []
    for name,(data,modes,_,_) in cases().items():
        if opts.large:
            if name!="edge-2-32":
                continue
        elif data["k"]!=2 or data["q"]>12 or len(data["coefficients"])!=4*data["q"]+1:
            continue
        for mode in modes:
            if mode not in {"exact","carrier","mesh"}:
                continue
            folder = opts.results/name
            inp = load(folder/"input.json")
            insist(inp==json.loads(json.dumps(data,default=str)),"input drift")
            old = load(folder/(mode+".json"))
            # Store only the extension. The baseline is independently replayed.
            path = opts.root/(name+"-"+mode+".json")
            if opts.generate and not path.exists():
                new = extend(inp,old,28)
                replay(name,mode,inp,old,new)
                patch = {key: {k:v for k,v in new[key].items() if k not in old[key]}
                         for key in ("bins","norms")}
                patch["choice"] = new["choice"]
                if new["choice"]!=old["choice"]:
                    patch["compiled"] = new["compiled"]
                save(path,patch)
            patch = load(path)
            new = restore(old,patch)
            entry = replay(name,mode,inp,old,new)
            if (name,mode)==("thermal-2-10","mesh"):
                missing = dict(patch)
                del missing["compiled"]
                reject(lambda: restore(old,missing), "implementation presence")
                stale = dict(patch,compiled=old["compiled"])
                reject(lambda: restore(old,stale), "stale cell implementation")
                reject(lambda: extend(inp,dict(new,compiled=old["compiled"])),
                       "stale cell implementation")
                insist(extend(inp,new)==new, "changed a winning implementation")
            if (name,mode)==("wave-2-4","exact"):
                snapshot = deepcopy(new)
                insist(extend(inp,new)==new and snapshot==new,"non-idempotent restart")
                bad = deepcopy(new)
                bad["bins"]["cells-swap"] = [[0,1,2,3],[4,5,6,7]]
                reject(lambda: extend(inp,bad), "changed cell proposal")
            rows.append(entry)
            print(name,mode,entry["hit"],entry["certified"],flush=True)
    if opts.large:
        insist([r["variant"] for r in rows]==["exact","carrier","mesh"],"large coverage")
    else:
        insist(len(rows)==16 and sum(r["optimum"] for r in rows)==12
               and sum(r["hit"] is True for r in rows)==11
               and [(r["case"],r["variant"]) for r in rows if r["hit"] is False]
               == [("thermal-2-4","exact")], "unexpected optimum set")
    table = opts.root/"study.csv"
    data = as_csv(rows).encode()
    if opts.generate and not table.exists():
        table.write_bytes(data)
    insist(table.read_bytes()==data,"changed results")
    if opts.large:
        print("Responses",len(rows),"exact two-site optimum checked")
    else:
        print("Responses",len(rows),"known optima",sum(r["optimum"] for r in rows),
              "same assignment",sum(r["hit"] is True for r in rows))


if __name__=="__main__":
    main()
