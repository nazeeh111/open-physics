"""Exact joined-block, deleted-term, and slab-coloring consistency checks."""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(2026121408)


def subsets(s):
    u = s
    while u:
        yield u
        u = (u - 1) & s


def expstar(k):
    f = [Q(1)] + [Q(0)]*(len(k)-1)
    for i in range(1, len(f)):
        f[i] = sum(k[j]*f[i ^ j] for j in subsets(i) if j & -i & i)
    return f


def logstar(f):
    k = [Q(0)]*len(f)
    for i in range(1, len(k)):
        k[i] = f[i]-sum(k[j]*f[i ^ j] for j in subsets(i) if j & -i & i and j != i)
    return k


def shift(x, y):
    k = [a-b for a,b in zip(logstar(x),logstar(y))]
    m = expstar(k)
    for i in range(len(k)):
        assert x[i] == y[i]+sum(y[i^s]*m[s] for s in subsets(i))
    return k


kills = nonzero = total = 0
for n in range(2, 8):
    for trial in range(13):
        l = [Q(0)] + [Q(1) if t.bit_count()==1 else Q(rng.randrange(-13,14),10000)
                      for t in range(1,1<<n)]
        g = expstar(l)
        assert min(g)>0 and logstar(g)==l
        i = 1<<rng.randrange(n)
        d = (rng.randrange(1<<n) & ~i) or ((1<<(n-1)) if i==1 else 1)
        u = [g[t]*g[t&~d&~i] for t in range(len(g))]
        v = [g[t&~d]*g[t&~i] for t in range(len(g))]
        h = shift(u,v)
        kills += sum(not (t & i and t & d) for t in range(len(g)))
        nonzero += sum(bool(p) for p in h)
        total += len(h)
        assert not any(h[t] for t in range(len(h)) if not (t & i and t & d))
assert nonzero > 800
print(total, "signed mixed-comparison terms,", kills, "forced cancellations,", nonzero, "nonzero terms")

cases = 0
for L, q, P in product((1,2,4,9,19), (1,3,8,15), (25,51,85,102)):
    if P<=8*L: continue
    circles=[]
    for s in range(q*P):
        bad=set()
        for p in range(1,min(4*q*L,s+1)):
            bad.add(circles[-p])
        if s>P*q-4*q*L:
            bad.update(circles[:s+4*q*L-P*q])
        z=0
        while z in bad: z+=1
        circles.append(z)
    assert max(circles)+1<=8*L*q
    for j in range(len(circles)):
        assert all(circles[(j+i)%len(circles)]!=circles[j] for i in range(1,4*q*L))
    cases += 1
print(cases,"periodic time-coloring bounds")
