"""Reproduce cubic Gaussian designs and check every member of the library."""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

from check import load,insist
from flat_check import audit,optimum,weight_lower
from flat_combine import LIBRARY,propose,verify,entries,optimize
from negative import reject
from report import as_csv


def report_price(x,upper=True):
    """Three significant digits rounded outwards."""
    insist(x>=0,"negative magnitude")
    if x==0:
        return "0"
    i = 0
    while x<100:
        x *= 10
        i -= 1
    while x>=1000:
        x /= 10
        i += 1
    v = -((-x)//1) if upper else x//1
    if v==1000:
        v = 100
        i += 1
    return f"{v//100}.{v%100:02d}e{i+2}"


def run(library=LIBRARY,recipes=None):
    if recipes:
        from flat_design import construct
        from poly import save
        library.mkdir(parents=True,exist_ok=True)
    source = load(recipes or library/"recipes.json")
    if recipes:
        local = library/"recipes.json"
        if not local.exists():
            with local.open("xb") as out:
                out.write(recipes.read_bytes())
        insist(load(local)==source,"recipe conflict")
    rows = []
    for item in source:
        m,tau = item["m"],Q(item["tau"])
        insist(tau in (1,Q(1,16)), "library temperature")
        p = library/f"{m}-{tau.denominator}.json"
        if recipes and not p.exists():
            proof = construct(m,item["n"],item["rho"],item["tau"],item["init"],item["bits"])
            audit(m,tau,proof)
            save(p,proof)
        proof = load(p)
        result = audit(m,tau,proof)
        limit = report_price(result["threshold"])
        insist(proof["bits"]==item["bits"] and 0<Q(limit)<1 and
               Q(limit)>=result["threshold"],"rounded tolerance")
        excl = result["cap_two"]>Q(limit)
        rows.append(dict(m=m,tau=tau,slots=m//3,harmonics=item["n"],bits=proof["bits"],
                         error_lower=report_price(result["raw_low"],False),
                         error_upper=report_price(result["raw_high"]),
                         quotient_upper=report_price(result["quotient"]),
                         sufficient_error=limit,cap_two_lower=report_price(result["cap_two"],False),
                         cap_two_excluded=int(excl)))
        print(m,tau,limit,excl,flush=True)
    f = library/"study.csv"
    table = as_csv(rows)
    if recipes and not f.exists():
        with f.open("x",encoding="utf-8") as out:
            out.write(table)
    insist(f.read_text(encoding="utf-8")==table,"library table drift")
    insist(len({(r["m"],r["tau"]) for r in rows})==len(rows)==20,"catalog size")
    return rows


def controls(library):
    p = load(library/"6-1.json")
    a = audit(6,1,p)
    h = a["threshold"]
    insist(optimum(6,1,h,p)[0]==1-h,"closed threshold")
    reject(lambda:optimum(6,1,h/2,p),"insufficient tolerance")
    reject(lambda:audit(6,0,p),"Gaussian parameter")
    reject(lambda:audit(12,1,p),"row count")
    for which,reason in enumerate(("nonreal numerator","stationarity","origin maximum")):
        bad = deepcopy(p)
        if which==0:
            bad["roots"][0][1][1] = 0
        elif which==1:
            bad["roots"][0][0][0] += 1
        else:
            bad["bits"] -= 4
        reject(lambda:audit(6,1,bad),reason)
    def trial(k,t,e):
        data = propose(k,Q(t),Q(e),library)
        return data,verify(k,Q(t),Q(e),data)
    insist(weight_lower(1,501)==weight_lower(Q(1),501)>0,"large exact coefficient")
    edge = [(2,16,Q("7.20e-4")),(4,16,Q("1.27e-9"))]
    boundary = Q(9,6259)
    for t in [1,Q(1)]:
        insist(optimize(4,t,boundary,edge)[0]==2,"inclusive price")
        insist(optimize(4,t,boundary-Q("1e-80"),edge)[0]==4,"strict price")
    data,a = trial(8,1,"1e-27")
    insist(a["cap_two_excluded"] and a["active"]==8,"eight slots")
    data,a = trial(12,"17/16","1e-7")
    insist(a["active"]<=12,"temperature combination")
    data,a = trial(16,"5/2","1e-7")
    insist(len(data["blocks"])>=2,"missing scaled block")
    for key,value,reason in [("constants",17,"constant count"),("multiplier","1","multiplier")]:
        reject(lambda:verify(16,Q("5/2"),Q("1e-7"),dict(data,**{key:value})),reason)
    bad = deepcopy(data)
    bad["blocks"][0]["repeat"] = True
    reject(lambda:verify(16,Q("5/2"),Q("1e-7"),bad),"bad integer")
    reject(lambda:verify(16,Q("3"),Q("1e-7"),data),"wrong target")
    small = dict(data,multiplier=str(1-Q("1e-42")))
    reject(lambda:verify(16,Q("5/2"),Q("1e-42"),small),"error budget")
    reject(lambda:propose(2,Q(3),Q("1e-4"),library),"no plan")
    from itertools import combinations_with_replacement
    # Exhaust the small library at several temperatures, independently
    # varying which block is used at a fractional scale.
    rows = entries(library)[:3]+[r for r in entries(library) if r[1]==1][:2]
    for tau in [Q("1/16"),Q("13/16"),Q("9/8"),Q("2")]:
        for eta in [Q("1e-2"),Q("1e-7"),Q("1e-28")]:
            opt = optimize(8,tau,eta,rows)
            best = None
            for length in range(1,5):
                for group in combinations_with_replacement(rows,length):
                    cost = sum(i[0] for i in group)
                    if cost>8:
                        continue
                    left = sum(i[1] for i in group)-16*tau
                    if left<0:
                        continue
                    for _,h,q in group:
                        if left<h:
                            loss = sum(i[2] for i in group)-q*left/h
                            if (1-eta)*loss <= eta*tau/(1+tau):
                                best = min(cost,best or 9)
            insist((opt[0] if opt else None)==best, "block minimum")


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--library",type=Path,default=LIBRARY)
    p.add_argument("--from-recipes",type=Path,
                   help="rebuild missing files in --library from these initial points")
    args = p.parse_args()
    rows = run(args.library,args.from_recipes)
    controls(args.library)
    print("Verified",len(rows),"cubic designs,",sum(r["cap_two_excluded"] for r in rows),
          "quadratic exclusions, allocation and rejection tests")
