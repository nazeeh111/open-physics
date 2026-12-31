"""Certify unequal real-root partitions by Bernstein subdivision and integer optimization."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import factorial, isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parents[1]
TEX = (HERE.parent if HERE.name == "anc" else HERE) / "norms.tex"
CASES = HERE / "cases" / "norms.json"
BASE = 480
SCALE = 1 << 48
ACCURACY = 10**12
# Real and imaginary parts are in units of 1/480.
ROOTS = ((-630,0), (-480,0), (-192,0), (180,0), (480,0), (588,0))
TESTS = ((3,(2,2,4,5,3,3)), (5,(2,3,6,6,4,2)), (6,(1,3,8,8,3,1)))


def check(value, context):
    if not value:
        raise ArithmeticError(context)


def bernstein(counts):
    # Integer polynomial modulus with linear factors multiplied by BASE.
    # Each coefficient carries its Bernstein binomial coefficient.
    p = [1]
    for m,(u,v) in zip(counts,ROOTS):
        l, r = -BASE-u, BASE-u
        block = (l*l+v*v, 2*(l*r+v*v), r*r+v*v)
        for _ in range(m):
            new = [0]*(len(p)+2)
            for i, value in enumerate(p):
                for j, coefficient in enumerate(block):
                    new[i+j] += value*coefficient
            p = new
    d = len(p)-1
    return tuple(c*factorial(i)*factorial(d-i) for i,c in enumerate(p)), factorial(d)


def split(row):
    # Both outputs have their denominator multiplied by 2^degree.
    n = len(row)-1
    first, last = [], []
    for i in range(n+1):
        first.append(row[0] << (n-i))
        last.append(row[-1] << (n-i))
        row = [x+y for x,y in zip(row,row[1:])]
    return tuple(first), tuple(reversed(last))


def bound(counts):
    row, den = bernstein(counts)
    stack = [(row,den,0)]
    lower, upper = 0, 0
    cells = 0
    while stack:
        r,d,depth = stack.pop()
        check(depth < 120, ("subdivision limit",counts))
        cells += 1
        lo = max(r[0],r[-1])
        hi = max(r)
        lower = max(lower, lo*SCALE//d)
        ceiling = (hi*SCALE+d-1)//d
        if ceiling*ACCURACY <= lower*(ACCURACY+1):
            upper = max(upper, ceiling)
            continue
        u,v = split(r)
        d <<= len(r)-1
        # Visit the side with the better observed value first.
        if max(u[0],u[-1]) > max(v[0],v[-1]):
            u,v = v,u
        stack.extend(((u,d,depth+1),(v,d,depth+1)))
    check(0 < lower <= upper and upper*ACCURACY <= lower*(ACCURACY+1), counts)
    return lower,upper,cells


def rounded_root(n,d):
    result=(isqrt(4*n*10**12//d)+1)//2
    return f"{result//10**6}.{result%10**6:06d}"


def example(k, counts):
    n=sum(counts)
    q,s=divmod(n,k)
    sizes=(q+1,)*s+(q,)*(k-s)
    values={}
    for size in sorted(set(sizes)):
        for pref in product(*(range(min(x,size)+1) for x in counts[:-1])):
            m=size-sum(pref)
            if 0<=m<=counts[-1]:
                v=pref+(m,)
                values[v]=bound(v)
    full=bound(counts)

    @lru_cache(None)
    def dp(remaining,step):
        if not any(remaining): return 1,1,1,()
        low=high=None
        ways=0
        split_high=()
        for pattern,(lo,hi,_) in values.items():
            if sum(pattern)!=sizes[step]: continue
            if not all(i<=j for i,j in zip(pattern,remaining)):
                continue
            rest=tuple(j-i for i,j in zip(pattern,remaining))
            dl,du,w,allocation=dp(rest,step+1)
            ways+=w
            if low is None or lo*dl<low:
                low=lo*dl
            if high is None or hi*du<high:
                high=hi*du
                split_high=(pattern,)+allocation
        check(low is not None, remaining)
        return low, high, ways, split_high

    low,high,ways,allocation=dp(counts,0)
    check(tuple(map(sum,zip(*allocation)))==counts, "witness counts")
    check(tuple(map(sum,allocation))==sizes, "witness sizes")
    ans=rounded_root(low,full[1]*SCALE**(k-1))
    check(ans==rounded_root(high,full[0]*SCALE**(k-1)),("rounding",k,ans))
    cells=full[2]+sum(a[2] for a in values.values())
    return dict(n=n,k=k,q=q,s=s,counts=list(counts),patterns=len(values),allocations=ways,
                cells=cells,cost=ans,witness=list(map(list,allocation)))


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    check(all(v==0 for u,v in ROOTS), "real roots")
    entries=[example(k,c) for k,c in TESTS]
    data=dict(denominator=BASE,roots=list(map(list,ROOTS)),tests=entries)
    lines=["% Generated with software/norms.py.",r"\newcommand{\normrows}{%"]
    for row in entries:
        print(row)
        lines.append(("{n} & {k} & {q} & {s} & {patterns} & {allocations:,} & {cost}"+r" \\").format(**row))
    table="\n".join(lines+["}"])+"\n"
    if args.write:
        CASES.write_text(json.dumps(data,indent=2)+"\n")
        TEX.write_text(table)
    check(json.loads(CASES.read_text())==data,"recorded examples")
    check(TEX.read_text()==table,"printed table")


if __name__=="__main__":
    main()
