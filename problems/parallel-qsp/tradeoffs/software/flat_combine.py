"""Choose and verify products of cubic Gaussian filters.

Only the proposal uses study.csv. Each exported result carries the
integer data needed for a check at an independently specified target.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from fractions import Fraction as Q
from pathlib import Path

from check import insist, load, nat, rational
from flat_check import audit,weight_lower

LIBRARY = Path(__file__).resolve().parents[1]/"counts"/"flat"


def verify(k,tau,eta,certificate):
    """No catalog, seeds or root solver. All substitutions are algebraic."""
    k,tau,eta = nat(k,1),rational(tau),rational(eta)
    insist(tau>0 and 0<eta<1,"target")
    insist(type(certificate) is dict and set(certificate)=={"multiplier","blocks","constants"},
           "plan fields")
    insist(rational(certificate["multiplier"])==1-eta,"multiplier")
    active = 0
    heat = budget = Q(0)
    rows = certificate["blocks"]
    insist(type(rows) is list and 0<len(rows)<=k//2,"plan size")
    for row in rows:
        insist(type(row) is dict and set(row)=={"m","base","scale_squared","repeat","factors"},
               "block fields")
        m = nat(row["m"],6)
        repeats = nat(row["repeat"],1)
        active += repeats*(m//3)
        insist(m%6==0 and active<=k,"degree budget")
        base,square = map(rational,(row["base"],row["scale_squared"]))
        insist(base>0 and 0<square<=1,"substitution")
        a = audit(m,base,row["factors"])
        heat += repeats*base*square
        budget += repeats*a["quotient"]*square
    insist(nat(certificate["constants"])+active==k,"constant count")
    insist(heat==tau,"wrong target")
    insist((1-eta)*budget<=eta*tau/(1+tau),"error budget")
    lower = weight_lower(tau,2*k+1)
    return {"slots":k,"active":active,"scalar_degree":6*active,
            "multiplier":1-eta,"cap_two_excluded":lower>eta}


def entries(library):
    rows = []
    with (library/"study.csv").open(encoding="utf-8",newline="") as src:
        for row in DictReader(src):
            base = Q(row["tau"])
            m = int(row["m"])
            insist(m>0 and m%6==0 and base in (Q(1,16),1),"catalog range")
            rows.append((m//3,int(16*base),Q(row["quotient_upper"])))
    return rows


def optimize(k,tau,eta,rows):
    """Least active count under the printed quadratic error budgets.

    At an extreme point of the scale LP for any selected multiset all
    positive scales except possibly one are one. Try that last block
    against every reachable full-block heat, measured in sixteenths.
    """
    k,tau,eta = nat(k,2),rational(tau),rational(eta)
    insist(tau>0 and 0<eta<1,"target")
    if not rows or tau>k*max(Q(h,16*n) for n,h,_ in rows):
        return None
    bound = eta*tau/((1-eta)*(1+tau))
    cells = [{0:(Q(0),None)}]
    for active in range(1,k+1):
        here = {}
        best = None
        for j,(n,h,price) in enumerate(rows):
            if n>active:
                continue
            for v,(loss,_) in cells[active-n].items():
                left = 16*tau-v
                if 0<left<=h:
                    candidate = (loss+price*(left/h),j,v,left/h)
                    if best is None or candidate<best:
                        best = candidate
                z = v+h
                if z<16*tau and loss+price<=bound:
                    new = loss+price,j
                    if z not in here or new<here[z]:
                        here[z] = new
        if best is not None and best[0]<=bound:
            _,j,v,q = best
            used = Counter({(j,q):1})
            cursor = active-rows[j][0]
            while cursor:
                _,j = cells[cursor][v]
                used[j,Q(1)] += 1
                cursor -= rows[j][0]
                v -= rows[j][1]
            insist(v==0, "backtrack")
            return active,used
        cells.append(here)
    return None


def propose(k,tau,eta,library=LIBRARY):
    tau,eta = Q(tau),Q(eta)
    rows = entries(library)
    found = optimize(k,tau,eta,rows)
    if found is None:
        raise ValueError("no plan under this catalog bound; feasibility remains open")
    active,used = found
    blocks = []
    for (j,q),count in sorted(used.items()):
        n,h,_ = rows[j]
        base = Q(h,16)
        p = load(library/f"{3*n}-{base.denominator}.json")
        blocks.append(dict(m=3*n,base=str(base),scale_squared=str(q),repeat=count,factors=p))
    plan = dict(multiplier=str(1-eta),blocks=blocks,constants=k-active)
    verify(k,tau,eta,plan)
    return plan


def main():
    import json
    p = ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("solve","verify"))
    p.add_argument("file",type=Path)
    p.add_argument("--slots",type=int,required=True)
    p.add_argument("--tau",type=Q,required=True)
    p.add_argument("--error",type=Q,required=True)
    p.add_argument("--library",type=Path,default=LIBRARY,help="only used for solve")
    args = p.parse_args()
    inputs = args.slots,args.tau,args.error
    if args.action=="solve":
        data = propose(*inputs,args.library)
        with args.file.open("x",encoding="utf-8") as f:
            f.write(json.dumps(data,separators=(",",":"))+"\n")
    result = verify(*inputs,load(args.file))
    print(json.dumps(result,default=str,sort_keys=True))


if __name__=="__main__":
    main()
