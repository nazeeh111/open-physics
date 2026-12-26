#!/usr/bin/env python3
"""Compile and replay the 18 extra filters using rational SU(2) rotations."""
import argparse
import csv
from fractions import Fraction as Q
import io
from math import comb
from pathlib import Path

from bench import key
from export import export_solution
from extended_basis import target
from join_batch import LARGER
from replay import decimal, shots
from rotations import certify
from solve import save
from synthesize import build, LIMIT, SHRINK
from verify import convolution, read, require


def compose(coefs):
    """Evaluate g(2x^2-1) exactly, with g in ascending powers."""
    result=[[Q(0),Q(0)] for _ in range(2*len(coefs)-1)]
    for i,pair in enumerate(coefs):
        for j in range(i+1):
            t=(-1)**(i-j)*comb(i,j)*2**j
            for j0,a in enumerate(pair):
                result[2*j][j0]+=t*Q(a)
    return [list(map(str,v)) for v in result]


def response(case,folder,poly):
    name=key(case)
    reduced=name=="entropy-28-2-0"
    path=(folder/"halved" if reduced else folder)/(name+".json")
    core=read(path)["core"]
    raw=export_solution(core)
    factors=[]
    full=[Q(1)]
    charges=[]
    for f in raw["factors"]:
        a=compose(f["coefficients"]) if reduced else f["coefficients"]
        deg=len(a)-1
        parity=reduced or f["definite_parity"]
        charges.append(deg if parity else 2*deg)
        factors.append(dict(coefficients=a,degree=deg,definite_parity=parity))
        x,y=zip(*[(Q(u),Q(v)) for u,v in a])
        full=convolution(full,[u+v for u,v in zip(convolution(x,x),convolution(y,y))])
    scale=Q(raw["recovery_amplitude"])
    require(len(full)==len(poly),"response length")
    error=sum(abs(scale*x-y) for x,y in zip(full,poly))
    return dict(format=raw["format"],factors=factors,depth=max(charges),
                queries=sum(charges),recovery_amplitude=str(scale),coefficient_bound=str(error))


def test(case,folder,make=False):
    name=key(case)
    p,bias=target(case)
    r=folder/"responses"/(name+".json")
    c=folder/"circuits"/(name+".json")
    fresh=response(case,folder,p)
    if make:
        for file in (r,c):
            file.parent.mkdir(exist_ok=True)
        if not r.exists():
            save(fresh,r)
    exported=read(r)
    require(exported==fresh,"stored response differs from allocated roots")
    if make and not c.exists():
        save(build(exported),c)
    gates=read(c)
    amp,errors,rot,all_errors=certify(p,2,exported,gates)
    require(Q(gates["shrink"])==SHRINK and max(errors)<LIMIT,"gate accuracy")
    require(0<=all_errors<=Q(1,10**10),"uniform circuit error")
    n=shots(amp)
    q=exported["queries"]
    h=exported["depth"]
    return dict(case=name,peak=h,queries=q,rotations=q+2,
                approximation=decimal(bias),sequence_error=decimal(max(errors)),
                rotation_bias=decimal(rot),implementation_error=decimal(all_errors),
                total_bias=decimal(bias+all_errors),amplitude=decimal(amp),
                weighted_cost=decimal((1+h)*amp**2),runs=n,copies=2*n,total_queries=q*n)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("folder",type=Path)
    ap.add_argument("--build",action="store_true")
    ap.add_argument("--only")
    args=ap.parse_args()
    root=Path(__file__).resolve().parent.parent
    cases=[tuple(c) for c in read(root/"reserves"/"validation-cases.json")]+list(LARGER)
    rows=[]
    for case in sorted(cases,key=lambda c:(key(c)!="sin-15-2-4",c[1],key(c))):
        if args.only and args.only!=key(case):
            continue
        print("begin",key(case),flush=True)
        row=test(case,args.folder,args.build)
        print("checked",key(case),row["peak"],row["runs"],row["implementation_error"],flush=True)
        rows.append(row)
    require(rows,"case")
    if not args.only:
        buf=io.StringIO()
        w=csv.DictWriter(buf,list(rows[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
        path=args.folder/"gates.csv"
        if args.build:
            path.write_bytes(buf.getvalue().encode())
        require(path.read_bytes()==buf.getvalue().encode(),"stale gate table")


if __name__=="__main__":
    main()
