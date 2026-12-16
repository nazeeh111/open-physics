#!/usr/bin/env python3
"""Finite controls for the signed-gas and stopping identities.

No lattice estimates or formal Yang--Mills claims are tested by these
identities.  Integers and fractions only, ordinary Python 3.10+.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod


A, B, H, X, Y = 1, 2, 4, 8, 16
BAD, MARK = A | B | H, X | Y
# The covered site bits are 1, 2 and 4. H has empty inventory.
# Extra support bits 32, 64, 128 and 256 stand for a site of overlap and a site
# read when H is present (64 and 256), and a spare site (128).
# On sites 8 and 16 place
# marks X and Y. Mark coverage and flag coverage are separate.
def inventory(u):
    return (3 if u & A else 0) | (4 if u & B else 0) | (u & MARK)


def subsets(s):
    a = s
    while True:
        yield a
        if not a:
            return
        a = (a-1) & s


def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b


def connected(groups):
    blocks = []
    for g in groups:
        kept = []
        for u in blocks:
            if g & u:
                g |= u
            else:
                kept.append(u)
        blocks = kept + [g]
    return tuple(sorted(blocks))


def model(j, far):
    # supply, support, base, change due to H
    terms = (
        (1, 1 | 32 | 64, 3+j, far),
        (2, 2 | 128, 1+j, 0),
        (4, 4 | 32, 2, 0),       # incompatible with the first
        (4, 4, 4, 0),
        (3, 3 | 64, 5, -far),
        (7, 7, -2, 0),
        (4, 1 | 4, 3, 0),        # requires A absent
        (1 | X, 1 | X | 32, -5, 0),
        (4 | Y, 4 | Y | 256, j-1, -far),
        (X, X | 32 | 64, 2, far),
        (Y, Y | 64, -3, far),
        (MARK, MARK, 1-j, 0),
    )
    def value(i, u):
        supply, support, base, extra = terms[i]
        if (supply & 7) and (supply & 7) != (inventory(u) & support & 7):
            return 0
        return base + (extra if u & H else 0)

    coeffs = []
    for i in range(len(terms)):
        c = {}
        for d in subsets(BAD):
            y = sum((-1)**((d^v).bit_count()) * value(i,v) for v in subsets(d))
            if y:
                c[d] = y
        for w in subsets(BAD):
            assert sum(c.get(v,0) for v in subsets(w)) == value(i,w)
        coeffs.append(c)

    @lru_cache(None)
    def families(t):
        if not t:
            return ((),)
        pivot = t & -t
        return tuple((i,) + rest for i,item in enumerate(terms)
                     if item[0] & pivot and (item[0] & t) == item[0]
                     for rest in families(t ^ item[0]))

    def conflicts(q):
        return [(i,l) for h,i in enumerate(q) for l in q[h+1:]
                if (terms[i][0] & 7) and (terms[l][0] & 7)
                and (terms[i][1] & terms[l][1])]

    def direct(u):
        return sum(prod(value(i,u) for i in q) for q in families(inventory(u))
                   if not conflicts(q))

    def diagram(u):
        total = 0
        for q in families(inventory(u)):
            edges = conflicts(q)
            choices = [[d for d in coeffs[i] if (d & u) == d] for i in q]
            for vv in product(*choices):
                incidences = [(terms[i][0] & MARK) | d | (1 << (i+5))
                              for i,d in zip(q,vv)]
                weight = prod(coeffs[i][d] for i,d in zip(q,vv))
                for active in product((0,1), repeat=len(edges)):
                    groups = list(bits(u)) + incidences
                    groups += [(1 << (5+i)) | (1 << (5+l))
                               for (i,l),a in zip(edges,active) if a]
                    if len(connected(groups)) == 1:
                        total += (-1)**sum(active) * weight
        return total

    g = {u: direct(u) for u in subsets(BAD | MARK)}
    assert all(g[u]>0 for u in subsets(BAD))
    k = {u: diagram(u) for u in subsets(BAD | MARK) if u}

    @lru_cache(None)
    def parts(s):
        if not s:
            return (((), 1),)
        return tuple(((u,) + q, k[u]*z) for u in subsets(s) if u & (s & -s)
                     and k[u] for q,z in parts(s^u))

    for u in subsets(BAD | MARK):
        assert g[u] == sum(z for _,z in parts(u))
    for t in (X,Y,MARK):
        kept = sum(z*g[BAD ^ a] for a in subsets(BAD) for q,z in parts(a|t)
                   if all(c & t for c in q))
        assert kept == g[BAD | t]
    return g, parts


def paired(left,right,split,require,drop_empty=False):
    # Each retained bad symbol is present in both copies. Deliberately
    # omitting the glue at H supplies a negative control.
    gl,pl = left
    gr,pr = right
    total = 0
    for a in subsets(BAD):
        if require == "variation" and not a & H:
            continue
        for sign,(s,t) in zip((1,-1),split):
            for q,z in pl(a|s):
                for r,w in pr(a|t):
                    other = [c ^ H ^ 32 if c & H else c for c in r] if drop_empty else r
                    blocks = connected(list(q) + list(other))
                    if not all(b & MARK for b in blocks):
                        continue
                    if require == "cov" and not any(b & MARK == MARK for b in blocks):
                        continue
                    total += sign * z*w*gl[BAD^a]*gr[BAD^a]
    return total


def signed():
    fixtures = fails = varies = 0
    for j in range(1,5):
        for far in (1,2,3):
            left, right = model(j, far), model(j, -far)
            g, h = left[0], right[0]
            cov = g[BAD|MARK]*g[BAD] - g[BAD|X]*g[BAD|Y]
            delta = g[BAD|MARK]*h[BAD] - g[BAD]*h[BAD|MARK]
            csplit = ((MARK,0),(X,Y))
            assert cov == paired(left,left,csplit,"cov")
            assert delta == paired(left,right,((MARK,0),(0,MARK)),"variation")
            fails += cov != paired(left,left,csplit,"cov",True)
            varies += delta != 0
            fixtures += 1
    assert fails and varies
    return fixtures, fails, varies


def stopping():
    # Generate a finite joint Markov chain in the filtration order. Its
    # Bayes reversal gives the fine-to-coarse trajectory. Independent
    # repair bits are revealed in the same order as the chain.
    paths = exponents = negative = 0
    for n in range(2,7):
        p = [[F(2+(i%3),7),F(6-(i%2),7)] for i in range(n)]
        f = [None]*n + [[F(-5),F(8)]]
        for i in reversed(range(n)):
            f[i]=[(1-u)*f[i+1][0]+u*f[i+1][1] for u in p[i]]
        for initial in (0,1):
            tower = badtower = 0
            moments = [0]*4
            caps = [0]*4
            for suffix in product((0,1),repeat=n):
                v=(initial,)+suffix
                w=prod(p[i][v[i]] if v[i+1] else 1-p[i][v[i]] for i in range(n)) / (2**n)
                for r in product((0,1),repeat=n):
                    paths += 1
                    j=next((i for i in range(n) if r[i] == v[i]),n)
                    val=f[j][v[j]]
                    tower += w*val
                    badtower += w*(f[0][initial] if v[n] else f[n][0])
                    for i,k in enumerate((1,2,3,4)):
                        moments[i] += w*abs(val)**k
                        caps[i] += w*sum(max(abs(x) for x in row)**k for row in f[:j+1])
            assert tower == f[0][initial]
            for i,k in enumerate((1,2,3,4)):
                assert abs(tower)**k <= moments[i] <= caps[i]
                exponents += 1
            negative += badtower != f[0][initial]
    assert negative
    return paths, exponents, negative


if __name__ == "__main__":
    print("gas fixtures, missed-H failures, nonzero variations", signed())
    print("paths, Jensen bounds, anticipative failures", stopping())
