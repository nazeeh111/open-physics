"""Distinct exterior roots for a purity-weighted Gaussian response."""
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path

from check import insist, load, root_list, verify, polynomial, individual
from count_check import GRID, audit
from poly import save, mul
from compact import group, filters


def radii(q):
    insist(type(q) is int and q>=3 and q%2==1, "odd local degree at least three")
    d = 1 << isqrt(q**3).bit_length()
    a = isqrt(2*q*d*d)
    a += int((2*a+1)**2 < 8*q*d*d)
    return d,[a+q//2-i for i in range(q)]


def data(q):
    d,nums = radii(q)
    # The negative root gives the plus sign 1+c*x.
    slopes = [Q(d,u) for u in nums]
    g = sum(slopes[:q//2+1])-sum(slopes[q//2+1:])
    insist(g>0 and 1>slopes[-1], "slope condition")
    bias = abs(2*sum(t*t for t in slopes)-1) + sum(t**4 for t in slopes)/(1-slopes[-1]**2)
    p = [1]
    for t in slopes:
        p = mul(p,[1,0,-2*t*t,0,t**4])
    rows = [list(range(q//2+1))+list(range(q+q//2+1,2*q))]
    rows.append(sorted(set(range(2*q))-set(rows[0])))
    return dict(k=2,q=q,basis="power",coefficients=p),rows,bias


def build(q):
    d,nums = radii(q)
    inp,rows,bias = data(q)
    p = inp["coefficients"]
    roots = [dict(f=[-u,d],multiplicity=2,precision=d.bit_length()-1,upper=[[u,0,0]])
             for u in [-v for v in nums]+nums]
    pts = root_list(p,roots)
    contiguous = [list(range(q)),list(range(q,2*q))]
    bins = {"slopes":rows, "by-sign":contiguous}
    # Cyclic assignment uses sorted real coordinates, reversing one side.
    ids = sorted(range(2*q),key=lambda i:pts[i][0])
    bins["stride"] = [sorted(ids[j::2]) for j in (0,1)]
    norms = {}
    caps = {}
    for name,pair in bins.items():
        for row in pair:
            key = ",".join(map(str,row))
            if name=="by-sign":
                w = [1 if row[0]==0 else -1,"0"]
                upper = individual(pts,row,w)[1]
            else:
                _,upper,w = group(pts,row,38)
            norms[key] = w
            caps[tuple(row)] = upper
    cert = dict(kind="product",variant="exact",polynomial=p,exhaustive=False,
                bias=[0,"0"],target_norm=[0,"100"],response_norm=[0,"100"],
                roots=roots,bins=bins,choice="slopes",norms=norms,
                compiled=filters(p,pts,rows,lambda row:caps[tuple(row)]))
    return inp,cert


def count_at_peak(inp,cert):
    """Split once at the sign change. Price all branches with one pair."""
    q = inp["q"]
    pts = root_list(polynomial(cert["polynomial"]),cert["roots"])
    order = sorted(range(2*q),key=lambda i:pts[i][0])
    first = cert["bins"][cert["choice"]][0]
    witness = cert["norms"][",".join(map(str,first))]
    x = round(Q(witness[0])*GRID)
    insist(0<x<=GRID,"positive witness")
    tree = [1,q]
    for j in range(1,q+1):
        t = x if 2*j>q else -x
        tree.append(["except" if j==q//2+1 else "test", t,-t,1])
    return dict(tree=tree,factor="1",order=order)


def produce(q,root):
    path = root/("gaussian-"+str(q))
    path.mkdir(parents=True,exist_ok=True)
    if (path/"product.json").exists():
        inp,cert = load(path/"input.json"),load(path/"product.json")
    else:
        inp,cert = build(q)
        save(path/"input.json",inp)
        save(path/"product.json",cert)
    report = verify(inp,cert)
    print("prices",q,{name:float(hi) for name,(lo,hi) in report["alternatives"].items()},
          float(report["implemented"]), float(data(q)[2]),flush=True)
    tree = count_at_peak(inp,cert)
    print(audit(inp,cert,tree),flush=True)
    save(path/"proof.json",tree)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("q",type=int,nargs="+")
    options=parser.parse_args()
    for q in options.q:
        produce(q,options.folder)
