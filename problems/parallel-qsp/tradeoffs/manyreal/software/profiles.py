"""Exact profile, matching and endpoint correction checks."""
from argparse import ArgumentParser
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
import json

HERE = Path(__file__).resolve().parents[1]
TEX = (HERE.parent if HERE.name == "anc" else HERE) / "powers.tex"
DATA = HERE / "cases" / "powers.json"
WIDTHS = (2, 3, 4, 5, 6, 8, 12, 16, 24, 32)


def need(value, context):
    if not value:
        raise ArithmeticError(context)


def rates(k):
    h = Q(k*k//4, k)
    c = (2*k)//3
    need(c == -(-2*(k-1)//3), k)
    a = Q(k-1, 4)
    b = (Q(c*(c-1), 4)+c*(k-c))/k
    both = Q(k*(3*k-1)//4, 2*k)
    return h, a, b, both


def powers():
    trials = 0
    for k in tuple(range(2, 72))+(81, 96, 127):
        h, a, b, both = rates(k)
        V = [[2*c-2*k*(r < c) for r in range(k)] for c in range(k)]
        B = list(range(k))
        need(all(sum(v)==0 for v in V), k)
        need(sum(B)==2*k*a, k)
        need(sum(max(r,4*r-2*k+2) for r in B)==2*k*b, k)
        single = joint = pure = 0
        for i, v in enumerate(V):
            single = max(single, sum(map(max, v, B)))
            for j, w in enumerate(V[i:],i):
                jval = sum(map(max, v, w, B))
                if 2*i>=j and 2*j>=k:
                    need(2*jval == i*(i-1)+4*i*(j-i)+4*j*(k-j), (k,i,j))
                joint = max(joint, jval)
                pure = max(pure, sum(map(max, v, w)))
                trials += 1
        need((pure, single, joint)==tuple(2*k*q for q in (h,b,both)), k)
        need(a<=h<=b<=both<=Q(k,2), k)
    print("threshold pairs", trials)


def dyadic():
    states = 0
    for k in (2, 4, 8, 16, 32, 64, 128):
        # In units of 1/(2k), x and y are the two excesses at a node.
        @lru_cache(None)
        def value(weight,x,y):
            if weight==k:
                return max(0,x,y)
            return max(
                value(2*weight, x+weight*(2*p-1), y+weight*(2*q-1))
                +value(2*weight, x-2*weight*p, y-2*weight*q)
                for p,q in product((0,1),repeat=2))
        _,a,_,c = rates(k)
        need(value(1,0,0)==2*k*(c-a), k)
        states += value.cache_info().currsize
        value.cache_clear()
    print("binary states", states)


def matching(lengths,c):
    k = len(lengths)
    score = [[sum(row[s:]) for s in range(k)] for row in lengths]
    labels = [[-1]*k for _ in range(k)]
    values = [None]*k
    for h in range(k):
        j = (c+h)%k

        @lru_cache(None)
        def solve(mask):
            block = mask.bit_count()
            if block==k:
                return 0, ()
            choices = []
            for s in range(k):
                if (mask>>s)&1 or labels[block][s]>=0:
                    continue
                rem,path = solve(mask | (1<<s))
                if rem is not None:
                    choices.append((score[block][s]+rem,(s,)+path))
            return max(choices) if choices else (None, ())

        value,path = solve(0)
        need(value is not None, "perfect matching")
        values[j] = value
        for i,s in enumerate(path):
            labels[i][s] = j
        solve.cache_clear()

    # Compare to direct integration of walks at every position.
    v = [c-k*(j<c) for j in range(k)]
    raw = [0]*k
    for row, walk in zip(lengths, labels):
        q = v.copy()
        for r, j in enumerate(walk):
            q = [u+1-k*(i==j) for i,u in enumerate(q)]
            if r+1<k:
                raw = [x+row[r]*y for x,y in zip(raw,q)]
        need(q==v, "return")
    for column in zip(*labels):
        need(sorted(column)==list(range(k)), "physical arms")
    L = sum(map(sum,lengths))
    need(raw==[L*u+sum(values)-k*s for u,s in zip(v,values)], "integral")
    need(sum(raw)==0 and sorted(raw)==raw and raw[-1]-raw[0]<=k*L, "hull")
    return labels,values,raw


def batches(rng):
    trials=0
    for k in range(2,10):
        if k<=3:
            cases=product((0,1),repeat=k*(k-1))
        else:
            cases=(tuple(rng.randrange(9) for _ in range(k*(k-1)))
                   for _ in range(16))
        for values in cases:
            rows = [values[i:i+k-1] for i in range(0,len(values),k-1)]
            for c in range(k):
                matching(rows,c)
                trials += 1
    print("matching batches", trials)
    example = matching([[4,1],[1,3],[2,2]],1)
    print("three-color example", example)
    return example


def rounding(rng):
    trials=0
    for k in range(2,45):
        h=rates(k)[0]
        for _ in range(64):
            m = rng.choice((31,89,128,1001))
            # All ceilings in units of 1/m, depth in the same units.
            D = rng.randrange(1,m+1)
            x = [rng.randint(-m,m) for _ in range(k)]
            y = [rng.randint(-m,m) for _ in range(k)]
            total = sum(x)-sum(y)
            raw = [k*(a-b)-total for a,b in zip(x,y)]
            den = k*D
            shifts = [z//den for z in raw]
            need(sum(raw)==0, "centering")
            order = sorted(range(k),key=lambda i: raw[i]%den,reverse=True)
            for i in order[:-sum(shifts)]:
                shifts[i]+=1
            need(sum(shifts)==0, "balance")
            worst = sum(max(a-D*z,b) for a,b,z in zip(x,y,shifts))
            need(worst<=max(sum(x),sum(y))+D*h, "rounding")
            tilt = [k*(b-a)+total for a,b in zip(x,y)]
            exact = sum(max(2*k*a+s,2*k*b-s) for a,b,s in zip(x,y,tilt))
            need(sum(tilt)==0 and exact==2*k*max(sum(x),sum(y)), "tilt")
            trials+=1
    print("integer and real adjustments", trials)


def texfrac(q):
    if q.denominator==1:
        return str(q.numerator)
    return str(q.numerator)+"/"+str(q.denominator)


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    rng=Random(2107)
    powers()
    dyadic()
    labels,scores,raw=batches(rng)
    rounding(rng)
    cases=[]
    for k in WIDTHS:
        h,a,b,c=rates(k)
        cases.append(dict(k=k,lower=texfrac(h),interior=texfrac(a),
                          interval=texfrac(b),compact=texfrac(c)))
    data=dict(batch=dict(lengths=[[4,1],[1,3],[2,2]],incoming=1,
                         rows=[[x+1 for x in row] for row in labels],
                         scores=scores,scaled_integrals=raw),
              widths=cases)
    content=json.dumps(data,indent=2)+"\n"
    lines=["% Generated with software/profiles.py.",r"\newcommand{\powerrows}{%"]
    for row in cases[:6]:
        cols = [str(row["k"])]+["$"+row[s]+"$" for s in ("lower","interval","compact")]
        lines.append(" & ".join(cols)+r" \\")
    table="\n".join(lines+["}"])+"\n"
    if args.write:
        DATA.write_text(content)
        TEX.write_text(table)
    need(DATA.read_text()==content, "recorded powers")
    need(TEX.read_text()==table, "printed powers")


if __name__=="__main__":
    main()
