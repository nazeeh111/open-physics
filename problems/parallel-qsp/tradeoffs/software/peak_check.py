"""Two evaluations for a product lower bound and exact Gaussian allocations.

Replays root isolation, response error, labels and continuous norm optima.
No root proposals, numerical maximization, sampled norm claims or hardware.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, prod
from pathlib import Path

from check import (endpoint_maxima, insist, load, nat, plus,
                   polynomial, rational, root_list, target, verify)


def distance(point,t):
    x,y,r = point
    return (max(0,abs(x-t)-r)**2+max(0,y-r)**2,
            (abs(x-t)+r)**2+(y+r)**2)


def two_probes(points,k,q,x=Q(-1),y=Q(1)):
    """Lower bound for the product of monic squared norms. Slack allowed."""
    x,y = rational(x),rational(y)
    insist(abs(x)<=1 and abs(y)<=1 and len(points)<=k*q,"probes or size")
    values = [sorted([distance(pt,x)[0],distance(pt,y)[0]]) for pt in points]
    if any(lo==0 for lo,hi in values):
        return Q(0)
    values.sort(key=lambda pair:pair[1]/pair[0],reverse=True)
    limit = min(len(points)//2,k*(q//2))
    return prod(lo if j<limit else hi for j,(lo,hi) in enumerate(values))


def endpoint_equality(points,rows):
    """Sufficient conditions for exact optimality at the endpoint lower bound."""
    k = len(rows)
    q = len(rows[0])
    if not q%2 or not all(len(r)==q for r in rows):
        return None
    losses,gains = [],[]
    high = Q(1)
    for row in rows:
        ends = endpoint_maxima(points,row)
        if not ends:
            return None
        t = max(ends)
        for i in row:
            x,y,r = points[i]
            if abs(x)<=r:
                return None
            preferred = 1 if x<0 else -1
            small = distance(points[i],-preferred)
            large = distance(points[i],preferred)
            if small[0]<=0:
                return None
            if preferred==t:
                gains.append(large[1]/small[0])
                high *= large[1]
            else:
                losses.append(large[0]/small[1])
                high *= small[1]
    if len(losses)!=k*(q//2) or (losses and min(losses)<max(gains)):
        return None
    return high


def compare(inp,proof,left=Q(-1),right=Q(1)):
    summary = verify(inp,proof)
    insist(proof["kind"]=="product","need a product")
    k,q,_ = target(inp)
    p = polynomial(proof["polynomial"])
    pts = root_list(p,proof["roots"])
    lower = p[-1]*two_probes(pts,k,q,left,right)
    rows = proof["bins"][proof["choice"]]
    exact = (left==-1 and right==1 and endpoint_equality(pts,rows) is not None)
    upper = summary["amplitude"][1]
    low = max(lower,summary["response_norm"][0])
    insist(0<low<=upper,"inconsistent bounds")
    return dict(raw_lower=low,raw_upper=upper,ratio_sq=Q(1) if exact else upper/low,
                for_object=summary["optimality_for"])


def projection(m):
    """Project the order 2m+4 Taylor sum onto degrees through 2m in x."""
    insist(type(m) is int and m>=12 and m%12==0,"projection size")
    n = 2*m+4
    c = [Q(0)]*(2*n+1)
    for j in range(n+1):
        factor = Q((-1)**j,64**j*factorial(j))
        for i in range(2*j+1):
            c[2*abs(j-i)] += factor*comb(2*j,i)
    # Recover power coefficients by the cosine recurrence.
    r = [Q(0)]
    a,b = [1],[0,1]
    for u in c[:2*m+1]:
        if u:
            r = plus(r,[u*v for v in a])
        a,b = b,plus([0]+[2*v for v in b],[-v for v in a])
    tail = Q(1,16**(n+1)*factorial(n+1))
    bias = sum(map(abs,c[2*m+1:]))+tail
    low = 2*abs(c[2*m+2])-bias
    insist(0<low<bias and bias<low*Q(1003,1000),"near-best error")
    insist(len(r)==2*m+1 and all(v==0 for v in r[1::2]),"even projection")
    return r,bias,low


def symmetric(points,rows):
    m=len(points)
    for row in rows:
        insist(sorted(row)==sorted(m-1-i for i in row),"split mirror")


def quadratic(points,rows):
    """Dual prices. Each mirror is optimal against its own two objects."""
    symmetric(points,rows)
    n = len(points)
    vals = [[distance(pt,t) for t in (-1,0,1)] for pt in points]
    types,weights = [],[]
    for p,u,v in vals:
        ends=[p[j]*v[j] for j in (0,1)]
        mid=[x*x for x in u]
        if ends[1]<=mid[0]:
            types.append(0)
            weights.append(mid)
        else:
            insist(mid[1]<=ends[0],"uncertain quadratic dual price")
            types.append(1)
            weights.append(ends)
    for i,j in combinations(range(n),2):
        if types[i]!=types[j]:
            p = max(vals[i][t][0]*vals[j][t][0] for t in (0,2))
            insist(p*p>=weights[i][1]*weights[j][1],"cross pair")
    return [prod(weights[i][side] for i in range(n//2)) for side in (0,1)]


def quartic(points,rows):
    symmetric(points,rows)
    for row in rows:
        pieces = []
        for i in row:
            if 2*i<len(points):
                x,y,r = points[i]
                # Mirror product as a polynomial in t=x_signal^2.
                c = [v*v for v in distance(points[i],0)]
                lo = 2*((y-r)**2-(abs(x)+r)**2)
                hi = 2*((y+r)**2-max(0,abs(x)-r)**2)
                pieces.append((hi+2,c[0]+min(lo,0),c[1]+max(hi,0)+1))
        (u,a,b),(v,c,d) = pieces
        insist(max(u*c,u*d)+max(v*a,v*b)<0,"quartic derivative")


def audit(m,proof):
    p,bias,lower_error = projection(m)
    layers = proof["roots"]
    pts = root_list(p,layers)
    insist(len(layers)==1 and layers[0]["multiplicity"]==1 and
           all(y>r and abs(x)>r and pts[m-1-i]==(-x,y,r)
               for i,(x,y,r) in enumerate(pts)), "mirror disks")
    # The polynomial is even. The disjoint reflected disks therefore
    # certify the exact pairing of roots z and -conj(z).
    costs = {}
    for q in (1,2,3,4):
        rows = proof["bins"][str(q)]
        insist(len(rows)==m//q and all(len(v)==q for v in rows) and
               sorted(nat(i) for v in rows for i in v)==list(range(m)), "allocation")
        if q%2:
            hi = endpoint_equality(pts,rows)
            insist(hi is not None,"endpoint optimality")
            lo = two_probes(pts,m//q,q)
        elif q==2:
            lo,hi = quadratic(pts,rows)
        else:
            quartic(pts,rows)
            costs[q] = (p[0],p[0])
            continue
        costs[q] = (p[-1]*lo,p[-1]*hi)
        insist(0<lo<=hi<lo*(1+Q(1,1<<60)),"wide optimum")
    insist(all(costs[j][0]>costs[i][1] for i,j in ((4,2),(2,3),(3,1))),
           "ordering changed")
    return costs,bias,lower_error


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path)
    p.add_argument("product",type=Path)
    p.add_argument("--left",type=Q,default=Q(-1))
    p.add_argument("--right",type=Q,default=Q(1))
    args=p.parse_args()
    from report import decimal
    report=compare(load(args.input),load(args.product),args.left,args.right)
    print({k:decimal(v,lower=k=="raw_lower") if isinstance(v,Q) else v
           for k,v in report.items()})
