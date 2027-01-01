"""Independent exact controls for the finite envelopes. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from random import Random
import re
import sys

S = Counter()
rng = Random(190419)


def need(q, what):
    if not q:
        raise ValueError(what)
    S[what] += 1


def vertex(k, c):
    # Twice-k scale. Keep the full negative entries on the prefix.
    return tuple(2*c - 2*k*(j <= c) for j in range(1, k+1))


def model(k):
    # The condition is the least integer reaching the displayed ceiling.
    c = next(i for i in range(k) if 3*i >= 2*(k-1))
    base = k*(k-1)//2
    B = c*(c-1)//2 + 2*c*(k-c)
    D = k*(3*k-1)//4
    return c, base, B, D


def exact(k):
    c, a, b, d = model(k)
    rows = [tuple(max(r, v) for r, v in enumerate(vertex(k, i))) for i in range(k)]
    scores = list(map(sum, rows))
    need(max(scores) == b, "direct single optimum")
    need(sum(i == b for i in scores) == 1 + int(k > 1 and k % 3 == 1),
         "complete tie count")
    need([i for i, v in enumerate(scores) if v == b] ==
         ([c,c+1] if c+1 < k and 3*c+2 == 2*k else [c]), "complete tie positions")
    need(6*b == 4*k*k-2*k-2*(k % 3 == 1), "modulo-three correction")
    need(2*(k*k//4) <= b and a <= b <= d, "half split and coefficient order")
    best = -1
    for i, row in enumerate(rows):
        for j, other in enumerate(rows):
            value = sum(max(x,y) for x,y in zip(row,other))
            best = max(best, value)
            S["ordered vertex pairs"] += 1
            lo, hi = sorted((i,j))
            if k <= 2*hi + 1 and hi <= 2*lo + 1:
                t = 2*lo - k
                need(k*(3*k-1) - 4*value == t*(t+1) + 2*(2*hi-k-lo)**2,
                     "saturated integer remainder")
    need(best == d, "direct pair optimum")
    i, j = k//2, (k+k//2)//2
    need(sum(max(x,y) for x,y in zip(rows[i],rows[j])) == d, "explicit attaining pair")
    return a,b,d


def mix(k):
    # A convex combination built directly from initial segment counts.
    p = [rng.randrange(15) for _ in range(k)]
    if not any(p):
        p[rng.randrange(k)] = 1
    avg = F(2*sum(i*t for i,t in enumerate(p)),sum(p))
    prefix=0
    out=[]
    for i in range(k):
        prefix += p[i]
        out.append(avg-2*k + F(2*k*prefix,sum(p)))
    return out


def overlap(k):
    n=rng.randrange(1,18)
    raw=[rng.randrange(15) for _ in range(n)]
    if not any(raw):
        raw[0]=1
    w=[F(t,sum(raw)) for t in raw]
    active=rng.randrange(n+1)
    both=rng.randrange(active+1)
    u=[[F(0)]*k if i>=active else mix(k) for i in range(n)]
    v=[[F(0)]*k if i>=both else mix(k) for i in range(n)]
    a,b,d=model(k)[1:]
    first=sum(w[:active])
    second=sum(w[:both])
    actual = 0
    for j in range(k):
        ex = (sum(w[i]*max(F(0),f[i][j]-j) for i in range(n)) for f in (u,v))
        actual += j + max(ex)
    cell = sum(w[i]*sum(max(j,u[i][j],v[i][j]) for j in range(k)) for i in range(n))
    upper = a+first*(b-a)+second*(d-b)
    need(actual <= cell <= upper, "weighted overlap")
    for row in u+v:
        N=F(rng.randint(10,120),10)
        for r,t in enumerate(row):
            need(max(0,(N+1)*t/2-N*r) <= max(0,t-r), "order reduction")


def main():
    data={}
    for k in range(1,65):
        data[k]=exact(k)
    for k in range(1,21):
        for _ in range(20):
            overlap(k)
    for k in (1,2,3,4,5,6,7,8,9,10):
        print("width",k,"twice-k-scaled envelopes",*data[k])
    # Challenge the three most tempting changes of convention.
    need(model(5)[0] != 2*(5-1)//3, "floor fails at five")
    need(model(4)[2] == 9 and model(4)[3] == 11, "two different envelopes at four")
    for k in (10**40, 10**40 + 1, 10**40 + 2):
        c=2*k//3
        score=c*(c-1)//2+2*c*(k-c)
        need(6*score==4*k*k-2*k-2*(k % 3 == 1), "large integer identities")
    if len(sys.argv)>1:
        rows=[]
        for line in Path(sys.argv[1]).read_text().splitlines():
            m=re.fullmatch(r"width (\d+) twice-k-scaled envelopes (\d+) (\d+) (\d+)",line)
            if m:
                k,*values=map(int,m.groups())
                need(data[k]==tuple(values), "original manuscript row")
                rows.append(k)
        need(rows==list(range(2,11)), "all reported manuscript rows")
    for key,count in sorted(S.items()):
        print(key,count)
    print("Exact finite controls passed")


if __name__ == "__main__":
    main()
