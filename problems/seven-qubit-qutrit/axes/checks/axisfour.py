"""Marked tableaux and logical projections for the four-copy calculation."""
from collections import Counter
from functools import cache, lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import factorial, gcd, prod
from operator import xor

def check(ok, why):
    if not ok:
        raise ValueError(why)


def sign(p):
    return (-1)**sum(i>j for a,i in enumerate(p) for j in p[a+1:])


def axis(t):
    return min(t,255-t)


G = tuple(permutations(range(4)))
LETTERS = tuple(16*a+b for a in range(8) for b in range(16)
                if a.bit_count() == b.bit_count())
UNITS = {v:1 << (3*j) for j,v in enumerate(LETTERS)}
ONE = (1,2,4,8)
TWO = (3,5,6)


def permute(g,x):
    return sum(((x>>i)&1)<<j for j,i in enumerate(g))


def mapping(g,h,transpose=False):
    # Row in the high nibble, column in the low nibble.
    a = [permute(g,i) for i in range(16)]
    b = [permute(h,i) for i in range(16)]
    if transpose:
        return bytes(axis(a[j]*16+b[i]) for i,j in product(range(16),repeat=2))
    return bytes(axis(a[i]*16+b[j]) for i,j in product(range(16),repeat=2))

def primitive(t):
    row = sorted((i,w) for i,w in t.items() if w)
    if not row:
        return ()
    d = gcd(*(w for _,w in row))*(1 if row[0][1]>0 else -1)
    return tuple((i,w//d) for i,w in row)

def logical(k,terms):
    check(k in (0,1,2),'transpose count')
    words = list(product(range(3),repeat=4))
    ids = {x:i for i,x in enumerate(words)}
    a = [[0]*81 for _ in words]
    for g,c in terms:
        check(tuple(g) in G and type(c) is int,'logical coefficient')
        for x in words:
            y = tuple(x[i] for i in g)
            u = ids[x[:k]+y[k:]]
            v = ids[y[:k]+x[k:]]
            a[u][v] += c
    check(a == list(map(list,zip(*a))),'logical symmetry')
    # Each logical test is a positive multiple of a projection.
    tr = sum(r[i] for i,r in enumerate(a))
    sq = sum(x*x for r in a for x in r)
    check(tr>0 and sq>0,'logical trace')
    for r in a:
        for j,s in enumerate(a):
            check(tr*sum(x*y for x,y in zip(r,s)) == sq*r[j],'logical square')
    return tr*tr//sq


@cache
def tables(shape):
    rows = [combinations_with_replacement(range(i,len(shape)),n)
            for i,n in enumerate(shape)]
    return tuple(t for t in product(*rows) if all(
        x<y for a,b in zip(t,t[1:]) for x,y in zip(a,b)))


@cache
def choices(t):
    m = sum(bool(row) for row in t)
    out = []
    for v in product(*(sorted(set(row)) for row in t[:m])):
        if len(set(v)) != m:
            continue
        tail = tuple(row[:row.index(x)]+row[row.index(x)+1:]
                     for x,row in zip(v,t))+t[m:]
        out.append((v,tail))
    return out


def charge(w,axes):
    return reduce(xor,(axes[x] for row in w for x in row),0)


def selected(shape,k):
    target = (1<<k)-1
    for a,b,c in product(*(tables(x) for x in shape)):
        d = charge(a,ONE)^charge(b,TWO)^charge(c,TWO)
        if d in (target,15-target):
            yield a,b,c


def letter(k,a,b):
    # Partial transpose then X conjugation on the first k slots.
    m = (1<<k)-1
    x = (a^b^m)&m
    return UNITS[axis(16*(a^x)+(b^x))]


def times(a,b):
    if not a or not b:
        return {}
    if len(a)>len(b):
        a,b = b,a
    if len(a)==1 and 0 in a and a[0]==1:
        return b
    t = {}
    for x,v in a.items():
        for y,w in b.items():
            j = x+y
            t[j] = t.get(j,0)+v*w
    return {j:v for j,v in t.items() if v}


@cache
def minor(k,kind,a,b):
    axes = ONE if kind==0 else TWO
    result = Counter()
    for g in permutations(range(len(a))):
        h = {0:sign(g)}
        for i,j in enumerate(g):
            x,y = axes[a[i]],axes[b[j]]
            row = {letter(k,x,y):1}
            if kind:
                row[letter(k,x,15-y)] = kind
            h = times(h,row)
        result.update(h)
    return {x:y for x,y in result.items() if y}


@lru_cache(maxsize=30000)
def entry(k,kind,t,u):
    if not t[0]:
        return {0:1}
    h = Counter()
    for a,v in choices(t):
        for b,w in choices(u):
            p = times(minor(k,kind,a,b),entry(k,kind,v,w))
            h.update(p)
    return {x:y for x,y in h.items() if y}
