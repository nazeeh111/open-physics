"""Rational certificates with growing support for balanced direct factorization.

The response is |P|^2/|P(1)|^2 on [0,1]. Map x to (x+1)/2 for [-1,1].
Each example uses a zero at zero and n-1 roots near the midpoint.
No root finding or numerical mesh is required.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import csv
import json
import os
from tempfile import NamedTemporaryFile


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def parameters(p, parity, gamma):
    need(type(p) is int and 8 <= p <= 18, "exponent 8 through 18")
    need(type(parity) is int and parity in (0,1), "parity")
    need(type(gamma) is int and gamma in (0,1,2,3,4), "spread 0 through 4")
    n = 2**p+parity
    k = n-1
    L = 2*sum(Q(1,3**(2*i+1)*(2*i+1)) for i in range(p+1))
    level = (1+(p+1)*L)*k
    h = level.numerator//level.denominator
    return n,k,h


def example(p,parity,gamma):
    n,k,h = parameters(p,parity,gamma)
    return {"power":p,"parity":parity,"spread":gamma,
            "amplitude_degree":n,"step":2*gamma,"denominator":k*k,
            "first_numerator":k*k+h-gamma*(k-1),"left_count":n//2}


def pair_product(a,b):
    """Binary splitting of an arithmetic progression. Return product and reciprocal sum."""
    if len(a)==1:
        return a[0], b
    m = len(a)//2
    x,l = pair_product(a[:m],b)
    y,r = pair_product(a[m:],b)
    return x*y,l*y+r*x


def bracket(a,b,n,places=10):
    """Enclose a/(b sqrt(n)) without a costly rational gcd."""
    k = 10**places
    u = a*k//b
    v = isqrt(u*u//n)
    # The first division loses < 1 before dividing by sqrt(n).
    # One adjacent comparison suffices for the exact lower tick.
    x = (a*k)**2
    y = b*b*n
    if (v+1)**2*y<=x:
        v += 1
    hi = v+int(v*v*y!=x)
    need(v*v*y<=x<=hi*hi*y,"decimal enclosure")
    return tuple(f"{z//k}.{z%k:0{places}d}" for z in (v,hi))


def verify(doc):
    need(type(doc) is dict and all(type(v) is int for v in doc.values()),"integer parameters")
    need({"power","parity","spread"}<=set(doc),"missing parameters")
    p,parity,gamma = (doc[k] for k in ("power","parity","spread"))
    need(doc==example(p,parity,gamma),"input definition and counts")
    n,k,D,q = doc["amplitude_degree"],doc["amplitude_degree"]-1,doc["denominator"],doc["left_count"]
    r = range(doc["first_numerator"],doc["first_numerator"]+doc["step"]*k,doc["step"]) if gamma else [doc["first_numerator"]]*k
    need(len(r)==k and D<r[0]<=r[-1]<3*D,"site range")
    # Products of z/(1-z) and sums of 1/z for the factors.
    # F takes the first q midpoint roots. G also has the zero at zero.
    A,U = pair_product(r[:q],D)
    B,V = pair_product(r[q:],D)
    e0 = sum(Q(1,factorial(j)) for j in range(17))
    need(A*B*(A*B)*e0.denominator <= D**k * e0.numerator * (k*A*B+U*B+V*A),
         "full right peak")
    need(B*B*e0.denominator <= D**(k-q)*e0.numerator*((k-q)*B+V),
         "second right peak")
    # First factor has peak at 0. Every competitor's row without the
    # zero has at least q midpoint roots and hence at least this price.
    lo,hi = bracket(A,D**q,n)
    return {"p":p,"parity":parity,"spread":gamma,"n":n,
            "support":n if gamma else 2,"normalized_lo":lo,"normalized_hi":hi}


def read(path):
    def unique(pairs):
        d = dict(pairs)
        need(len(d)==len(pairs),"duplicate key")
        return d
    return json.loads(path.read_text(encoding="utf-8"),object_pairs_hook=unique)


def run(folder,build=False):
    if build:
        folder.mkdir(parents=True,exist_ok=True)
    rows=[]
    for p in (8,10,12,14,16):
        for parity in (0,1):
            for gamma in (0,2,4):
                target = folder/f"window-{p}-{parity}-{gamma}.json"
                claim = example(p,parity,gamma)
                if build and not target.exists():
                    verify(claim)
                    with NamedTemporaryFile(mode="w",encoding="utf-8",dir=folder,delete=False) as f:
                        tmp=Path(f.name)
                        json.dump(claim,f,separators=(",",":"))
                        f.write("\n")
                    try:
                        need(read(tmp)==claim,"readback")
                        os.link(tmp,target)
                    finally:
                        tmp.unlink()
                observed=read(target)
                need(observed==claim,"wrong example")
                checked=verify(observed)
                rows.append(checked)
                print(p,parity,gamma,rows[-1]["normalized_lo"],flush=True)
    file=folder/"limits.csv"
    if build and not file.exists():
        with NamedTemporaryFile(mode="w",encoding="ascii",newline="",dir=folder,delete=False) as f:
            tmp=Path(f.name)
            w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
            w.writeheader()
            w.writerows(rows)
        try:
            os.link(tmp,file)
        finally:
            tmp.unlink()
    with file.open(encoding="ascii",newline="") as f:
        reader=csv.DictReader(f)
        need(reader.fieldnames==list(rows[0]),"output table header")
        observed=list(reader)
    need(observed==[{k:str(v) for k,v in row.items()} for row in rows],"wrong output table")


if __name__=="__main__":
    a=ArgumentParser(description=__doc__)
    a.add_argument("input",type=Path)
    a.add_argument("--build",action="store_true",help="assemble missing entries in a data directory")
    v=a.parse_args()
    if v.input.is_file():
        need(not v.build,"supply a directory with --build")
        print(json.dumps(verify(read(v.input)),sort_keys=True))
    else:
        run(v.input,v.build)
