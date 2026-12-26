#!/usr/bin/env python3
"""Same maximum depth, with both serial Chebyshev orders and parallel words."""
import argparse
import csv
from fractions import Fraction as Q
import io
from pathlib import Path

from basis import optimize
from bench import key
from coupled_check import check
from extended_basis import target
from join_batch import LARGER
from replay import decimal, interval, shots
from solve import save
from verify import read, require


def interpolate(values, height, grid=40):
    """Represent a linear functional on odd polynomials by point evaluations.

    Improve the sum of absolute weights by signed basis exchanges. Any exact
    representation suffices. The checker tests the resulting moments directly.
    """
    n = len(values)
    pts = list(range(1,grid+1))
    selected = [grid*(i+1)//n for i in range(n)]
    require(len(set(selected))==n and selected[0]>0,"increase interpolation grid")
    # Apply the functional to the odd monomials, using powers of grid*x.
    # T_1=x and x T_j = (T_(j+1)+T_(j-1))/2 for j>=1.
    from math import comb, prod
    m = [sum(comb(2*i+1,i-j)*values[j] for j in range(i+1)) *
         Q(grid**(2*i+1),4**i) for i in range(n)]
    seen = set()
    for _ in range(200):
        def lagrange(u):
            den, p = u,[1]
            for v in selected:
                if v==u:
                    continue
                den *= u*u-v*v
                p = [x-y*v*v for x,y in zip([0]+p,p+[0])]
            return p,den

        def variable(i,x):
            num = x*prod(x*x-v*v for v in selected if selected[i]!=v)
            return Q(num,rows[i][1])

        rows = [lagrange(u) for u in selected]
        w = [sum(a*b for a,b in zip(p,m))/den for p,den in rows]
        if sum(map(abs,w)) <= height or tuple(selected) in seen:
            break
        seen.add(tuple(selected))
        signs = [1 if v>=0 else -1 for v in w]
        price, move = 1, None
        for x in pts:
            if x in selected:
                continue
            b = [variable(i,x) for i in range(n)]
            t = sum(s*r for s,r in zip(signs,b))
            if abs(t)>price:
                direction = 1 if t>0 else -1
                ratio,i = min((w[j]/(direction*v),j) for j,v in enumerate(b)
                              if direction*v*signs[j]>0)
                if ratio>0:
                    price,move = abs(t),(i,x)
        if move is None:
            break
        selected[move[0]]=move[1]
    else:
        raise ArithmeticError("interpolation pivot limit")
    return [[str(Q(x,grid)),str(v)] for x,v in sorted(zip(selected,w)) if v]


def certificate(p, m, weighted):
    from math import isqrt
    support, y = optimize(p,2,m,weighted,serial_cap=True)
    proof = dict(depth=m, weighted=weighted, dual=list(map(str,y)),
                 support=[],interpolation={})
    for word,a in sorted(support.items()):
        if word and word[0]<0:
            proof["support"].append(["serial",[-word[0]],str(a)])
        else:
            proof["support"].append(["parallel",list(word),str(a)])
    v = []
    for j in range(1,m+1,2):
        v.append(y[j//2]-(v[-1] if v else 0))
        price = isqrt((1+j)*2**48) if weighted else 1
        proof["interpolation"][str(j)] = interpolate(v,price)
    return proof


def compare(case, path, build):
    name = key(case)
    p,_ = target(case)
    m=(case[1]+1)//2
    proof = read(path) if path.exists() else {}
    row=dict(case=name, cap=m)
    for objective in ("A","W"):
        weighted=objective=="W"
        new=objective not in proof
        if new and build:
            proof[objective]=certificate(p,m,weighted)
        result=check(p,m,weighted,proof[objective])
        if new:
            save(proof,path)
        interval(row,objective,result["bounds"])
        row["full_"+objective+"_lo"]=decimal(result["full_lower"],False)
        if not weighted:
            count=shots(result["bounds"][1])
            # Resource columns are for A, with the W optimum reported separately.
            row.update(runs=count, copies_mean_hi=decimal(count*result["copies"]),
                       queries_mean_hi=decimal(count*result["queries"]),
                       words=result["words"],orders=result["orders"])
    return row


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("folder",type=Path)
    ap.add_argument("--build",action="store_true")
    ap.add_argument("--only")
    args=ap.parse_args()
    root=Path(__file__).resolve().parent.parent
    cases=[tuple(c) for c in read(root/"reserves"/"validation-cases.json")]+list(LARGER)
    sub=args.folder/"coupled"
    if args.build:
        sub.mkdir(parents=True,exist_ok=True)
    rows=[]
    for case in cases:
        name=key(case)
        if args.only and args.only!=name:
            continue
        print("begin",name,flush=True)
        row=compare(case,sub/(name+".json"),args.build)
        print("checked",name,row["runs"],row["W_hi"],row["full_A_lo"],flush=True)
        rows.append(row)
    require(rows,"case")
    if not args.only:
        buf=io.StringIO()
        w=csv.DictWriter(buf,list(rows[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
        path=args.folder/"coupled.csv"
        if args.build:
            path.write_bytes(buf.getvalue().encode())
        require(path.read_bytes()==buf.getvalue().encode(),"stale coupled comparison")


if __name__=="__main__":
    main()
