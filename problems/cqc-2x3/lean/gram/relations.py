"""Exact column relations in the singular small-square Gram witnesses."""
import argparse
import json, gzip
from fractions import Fraction
from math import lcm
from pathlib import Path
from collections import Counter
from itertools import chain


def full(block):
    d,*tri = block
    return [[tri[min(i,j)][abs(i-j)] for j in range(len(tri))] for i in range(len(tri))]


def null(A):
    n = len(A)
    t = [row[:] for row in A]
    m, r, idx, base = 1, 0, [], []
    for k in range(n):
        b=t[k][k]
        if not b:
            if any(t[k][j] for j in range(k+1,n)):raise ValueError('pivot')
            continue
        if b<0:raise ValueError('negative')
        idx.append(k)
        row=t[k][:]
        for i in range(k+1,n):
            for j in range(i,n):
                v,err=divmod(b*t[i][j]-t[k][i]*t[k][j],m)
                if err:raise ValueError('division')
                t[i][j]=v
        m=b
    complement=[k for k in range(n) if k not in idx]
    for j in complement:
        z=[0]*n;z[j]=1
        for i in reversed(idx):
            z[i]=-sum(Fraction(t[i][q])*z[q] for q in range(i+1,n) if z[q])/t[i][i] if any(t[i][q] and z[q] for q in range(i+1,n)) else 0
        d=lcm(*(x.denominator for x in z))
        base.append({k:int(d*x) for k,x in enumerate(z) if x})
    return idx,complement,base


def require(a):
    if not a:raise ValueError('nonzero kernel residual')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument("witness", type=Path)
    parser.add_argument("output", type=Path)
    args=parser.parse_args()
    raw=json.loads(gzip.decompress(args.witness.read_bytes()))
    out={}
    for i in range(4):
        ix,zeros,k=null(full(raw['00'][i]))
        print(i,len(ix),zeros,Counter(chain.from_iterable(z.values() for z in k)).most_common(11),flush=True)
        print(k[:2],flush=True)
        out[i]={'keep':ix,'omit':zeros,'relations':k}
        for key in raw:
            A=full(raw[key][i])
            require(all(sum(c*row[j] for j,c in z.items())==0 for row in A for z in k))
        print('shared kernel at all vertices',i,flush=True)
    args.output.write_text(json.dumps(out,indent=2))
