"""Certify a unique optimum by giving upper prices on the chosen rows.

A strict proof succeeds if every other q-subset has a probe above its
price product. Cancel any common selected rows in a competing assignment.
The remaining price products agree, so at least one strict inequality
makes the new assignment worse. Labelled partitions ignore row order.
The search below is only a proposal. Replay uses standard Python integers.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
from pathlib import Path
import argparse
import check
from check import insist, individual, load, nat


def partition(points, groups, witnesses):
    q = len(groups[0])
    n = len(points)
    insist(q >= 1 and len(groups) >= 2 and all(len(g)==q for g in groups)
           and sorted(nat(i) for g in groups for i in g)==list(range(n)),
           "full bins required")
    insist(len(witnesses)==len(groups), "witness count")
    upper = {tuple(sorted(g)):individual(points,g,w)[1]
             for g,w in zip(groups,witnesses)}
    return n,q,upper


def verify(points, groups, witnesses, proof):
    n,q,upper = partition(points, groups, witnesses)
    insist(proof["format"]=="strict-rows-1","price format")
    g = nat(proof["grid"],1)
    scale = g**(2*q)
    prices = [nat(x,1) for x in proof["prices"]]
    insist(len(prices)==n, "price count")
    size = comb(n,q)
    special = {}
    for i,t in proof["probes"]:
        insist(nat(i)<size and i not in special and type(t) is int and abs(t)<=g,
               "bad probe")
        special[i] = t
    rects = [(((x-r)*g)//1,-((-(x+r)*g)//1),max(0,((y-r)*g)//1)**2)
             for x,y,r in points]

    def distance(i,t):
        a,b,y2 = rects[i]
        return max(a-t,t-b,0)**2+y2

    fixed = [[distance(i,t) for i in range(n)] for t in (-g,0,g)]
    gap = None
    for j,row in enumerate(combinations(range(n),q)):
        price = prod(prices[i] for i in row)
        if row in upper:
            insist(j not in special and upper[row]*scale<=price,"selected row underpriced")
            continue
        lo = max(prod(h[i] for i in row) for h in fixed)
        if j in special:
            lo = max(lo,prod(distance(i,special[j]) for i in row))
        insist(lo>price,"alternative price failed")
        if gap is None or lo*gap.denominator<price*gap.numerator:
            gap = Q(lo,price)
    insist(gap is not None and gap>1,"no strict gap")
    return dict(unique=True,rows=size,extra=len(special),gap=gap)


def propose(points, groups, witnesses):
    """Ask HiGHS for a strict margin and round prices on a dyadic grid."""
    from math import exp, log
    from numpy import asarray, arange, ones, r_, repeat, zeros
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix, hstack
    from cover import GRID, tuples
    n,q,upper = partition(points, groups, witnesses)
    rows,base,best,probe = tuples(points,n,q)
    count = len(rows)
    mask = asarray([row in upper for row in rows])
    M = csr_matrix((ones(count*q),(repeat(arange(count),q),
                                   asarray(rows).ravel())),shape=(count,n))
    c = asarray([log(upper[row]) if row in upper else log(v/GRID**(2*q))
                 for row,v in zip(rows,best)])
    ans = linprog(r_[zeros(n),-1],
                  hstack([M[~mask],ones(((~mask).sum(),1))]),c[~mask],
                  hstack([M[mask],zeros((mask.sum(),1))]),c[mask],
                  bounds=(None,None),method="highs",
                  options={"dual_feasibility_tolerance":1e-10,
                           "primal_feasibility_tolerance":1e-10})
    insist(ans.success and ans.x[-1]>0,"no strict price proposal")
    prices = [max(1,round(exp(x)*GRID**2)) for x in ans.x[:-1]]
    for row,bound in upper.items():
        last = bound*GRID**(2*q)/prod(prices[i] for i in row[:-1])
        prices[row[-1]] = -((-last)//1)
    extra = [[i,probe[i]] for i,row in enumerate(rows)
             if row not in upper and base[i]<=prod(prices[j] for j in row)]
    proof = dict(format="strict-rows-1",grid=GRID,prices=prices,probes=extra)
    verify(points,groups,witnesses,proof)
    return proof


def direct(inp,checkpoint):
    insist(checkpoint["kind"]=="product","direct checkpoint required")
    result = check.verify(inp,checkpoint)
    pts = check.root_list(check.polynomial(checkpoint["polynomial"]),checkpoint["roots"])
    groups = checkpoint["bins"][checkpoint["choice"]]
    wit = [checkpoint["norms"][",".join(map(str,g))] for g in groups]
    insist(len(pts)==len(groups)*inp["q"],"requires saturated capacity")
    return pts,groups,wit,result["optimality_for"]


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("checkpoint",type=Path)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("--generate",action="store_true")
    args = parser.parse_args()
    pts,groups,wit,scope = direct(load(args.input),load(args.checkpoint))
    if args.generate and not args.certificate.exists():
        from poly import save
        save(args.certificate,propose(pts,groups,wit))
    report = verify(pts,groups,wit,load(args.certificate))
    print("Unique labelled optimum for",scope,"with",report["rows"],
          "rows and",report["extra"],"additional probes")
