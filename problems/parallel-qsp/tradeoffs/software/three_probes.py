"""A finite lower bound using a majority in complete odd rows.

Any set of (q-1)k+l labels forces l complete rows inside that set.
In each row at least (q+1)/2 objects favor the same one of two
points. Test the remaining rows at a third point. The ordering
only chooses candidate sets. The proof covers every assignment.
"""
from fractions import Fraction as Q
from math import prod
from check import insist,nat,rational
from peak_check import distance


def majority(points,k,q,base=0,left=-1,right=1):
    nat(k,1)
    nat(q,1)
    insist(q%2==1 and len(points)<=k*q,"odd cap or capacity")
    base,left,right = map(rational,(base,left,right))
    insist(max(abs(base),abs(left),abs(right))<=1,"probe range")
    ref = [distance(p,base) for p in points]
    origin = prod((lo for lo,_ in ref),start=Q(1))
    if not origin:
        return Q(0),0
    def ratios(point,hi):
        return tuple(sorted(distance(point,t)[0]/hi for t in (left,right)))
    gains = [ratios(p,hi) for p,(_,hi) in zip(points,ref)]
    best = Q(1),0
    for j in (0,1):
        if j:
            order = sorted(gains,key=lambda v:v[1],reverse=True)
        else:
            order = sorted(gains,key=lambda v:(v[0]==0,v[1]/v[0] if v[0] else v[1]),
                           reverse=True)
        center = (q-1)*k
        for l in range(1,len(order)-center+1):
            take = order[:center+l]
            lo = sorted(a for a,_ in take)
            hi = sorted(b for _,b in take)
            lower = prod(lo[:l*(q//2)])*prod(hi[:l*((q+1)//2)])
            if lower>best[0]:
                best = lower,l
    return origin*best[0],best[1]


if __name__=="__main__":
    from argparse import ArgumentParser
    from pathlib import Path
    from check import load, verify, root_list, polynomial, target
    from report import decimal
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input",type=Path)
    ap.add_argument("proof",type=Path)
    ap.add_argument("--at",type=Q,nargs=3,default=[0,-1,1],
                    metavar=("BASE","LEFT","RIGHT"))
    args = ap.parse_args()
    data,proof = load(args.input),load(args.proof)
    k,q,_ = target(data)
    report = verify(data,proof)
    insist(proof["kind"]=="product","product needed")
    p = polynomial(proof["polynomial"])
    points = root_list(p,proof["roots"])
    val,rows = majority(points,k,q,*args.at)
    print("Squared norm lower bound for",report["optimality_for"],
          decimal(max(val*p[-1],report["response_norm"][0]),lower=True),
          "forced rows",rows)
