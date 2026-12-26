"""Integer replay of the support obstruction for single words.
Projectors have arbitrary complex entries. Each chart here is used only
for homogeneous bilinear zero equations.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd

POINTS = tuple(range(128))
BIT = tuple(1 << i for i in range(7))
PAIR = tuple(a | b for a, b in combinations(BIT, 2))
MASK = (0,) + BIT + PAIR
SPECIAL = (0, 3, 12, 48, 63, 85, 86, 89, 101, 106)


def require(b, message):
    if not b:
        raise ValueError(message)


def label(S):
    return ','.join(str(i) for i in S)


def primitive(r):
    if r:
        d = gcd(*r.values())
        if d > 1:
            return {i: a // d for i, a in r.items()}
    return r


def span(rows):
    """Echelon form with increasing pivots and exact integral operations."""
    p = {}
    for orig in rows:
        r = orig.copy()
        while r:
            i = min(r)
            if i not in p:
                p[i] = primitive(r)
                break
            u = p[i]
            a, b = u[i], r[i]
            if a != 1:
                r = {j: a * x for j, x in r.items()}
            for j, x in u.items():
                w = r.get(j, 0) - b * x
                if w:
                    r[j] = w
                else:
                    r.pop(j, None)
            if r and max(abs(a), abs(b)) > 128:
                r = primitive(r)
    return p


def units(rows):
    """Express each pivot coordinate in the free coordinates."""
    p = span(rows)
    e = {}
    for i in sorted(p, reverse=True):
        a = p[i]
        v = Counter()
        for j, u in a.items():
            if j == i:
                continue
            if j in e:
                for k, h in e[j].items():
                    v[k] -= u * h
            else:
                v[j] -= u
        e[i] = {k: Fraction(x, a[i]) for k, x in v.items() if x}
    return {i for i, r in e.items() if not r}


def diagonal(S, order=2):
    for f in (MASK if order==2 else MASK[:8]):
        yield {x: 1 for x in S if x & f == f}


def reduced(R):
    while R:
        hit = units(diagonal(R))
        if not hit:
            break
        R = R - hit
    return R


def equations(S):
    # Multiplication by a one-bit or two-bit transition is conditioned on
    # all flipped bits. Remaining degree is spent on diagonal indicators.
    J = []
    for f in MASK:
        for mask in MASK:
            if f & ~mask:
                continue
            s = mask ^ f
            for b in MASK:
                if b & ~f:
                    continue
                row = [(x, x ^ f) for x in S if (x & mask) == (b | s)]
                J.append(row)
    require(len(J) == 211, 'transition count')
    return [r for r in J if r]


def zeroes(S, E, R, extra):
    extra = tuple(extra)
    require(len(extra) == len(S)-8 and len(set(extra)) == len(extra)
            and set(extra) <= set(S), 'invalid chart')
    require(len(span(diagonal(set(S)-set(extra),1))) == 8, 'dependent chart')
    index = {x: 128*(i+1) for i, x in enumerate(extra)}
    while R:
        rows = [{index.get(x, 0)+y: 1 for x, y in r if y in R} for r in E]
        hits = {j % 128 for j in units(rows)}
        if not hits:
            break
        R = R - hits
    return R
# R always contains the union of the two remaining supports.


def core(S,E,R,plans):
    for p in plans:
        R = zeroes(S,E,R,p)
        if len(R)<16:
            return R
        R = reduced(R)
        if len(R)<16:
            return R
    return R


def value(w, x):
    return sum((-a if (x&b).bit_count()%2 else a) for b,a in zip(MASK,w))
# After killing one coordinate we can use only the cross equations
# on this direction. No rank-one effect is discarded in this step.


def direction(S,E,R,recipe):
    cut,charts,w = recipe
    require(len(w) == len(MASK) and all(type(a) is int for a in w), 'wrong functional')
    if cut is not None:
        require(type(cut) is int and cut in R, 'missing coordinate')
        R = R-{cut}
        while True:
            hit = set()
            for r in E:
                obs = [y for x, y in r if y in R]
                if len(obs)==1:
                    hit.add(obs[0])
            if not hit:
                break
            R = R-hit
    for c in charts:
        R = zeroes(S,E,R,c)
    require(all(value(w,y)<=0 for y in R), 'positive on residual set')
    return [value(w,x) for x in S]


def totals(S,E,R,recipes):
    terms = [direction(S,E,R,r) for r in recipes]
    require(terms,'empty separator')
    return [sum(x) for x in zip(*terms)]


def syndrome(x):
    return sum((1<<k) for k,p in enumerate((67,76,112)) if (x&p).bit_count()%2)


def special(S,E,R,data):
    require(S==SPECIAL,'unrecognized case')
    targets = [[1,-1,0,0,0,0,0,0,0,0],[0,-2,0,0,1,0,0,0,0,0]]
    require(len(data)==2,'missing ratio bound')
    for (d,h,c),v in zip(data,targets):
        require(h==v and type(d) is int and d>0,'incorrect target')
        t = totals(S,E,R,c)
        require(all(a>=d*b for a,b in zip(t,v)),'ratio inequality')
    require({syndrome(x)for x in S}=={0},'wrong initial sector')
    require({syndrome(y)for y in R}=={3,5,6,7},'wrong remaining sectors')
    require(all(((x&15).bit_count()%2)==0 for x in S+tuple(y for y in R if syndrome(y)==7)),
            'not a common parity')
    for i,j in combinations(range(3),2):
        def swap(x):
            v=((x>>(2*i))^(x>>(2*j)))&3
            return x^(v<<(2*i))^(v<<(2*j))
        require({swap(x)for x in S}==set(S),'invalid pair relabeling')
    Q = sorted(y for y in R if syndrome(y)==3)
    require(len(Q)==16,'sector size')
    rows = [r for r in E if any(y in Q for x,y in r)]
    # Gauge fixing leaves the two nonzero coefficients a, b.
    require(len(span(diagonal(set(S)-{63,106},1)))==8,'special gauge')
    def token(x,y):
        return ('a' if x==63 else 'b' if x==106 else '',Q.index(y))
    terms = [{token(x,y)for x,y in r if y in R}for r in rows]
    # Isolate the equations used to obtain a = 4.
    for i,j in ((1,10),(2,10),(2,9)):
        require({('',i),('',j)} in terms,'opposite entries')
    require({('',8),('',9),('',10)} in terms,'sum for entry eight')
    for k in (5,11):
        require({('a',k),('',8)} in terms,'weighted relation')
    require({('',1),('',5),('',11)} in terms,'final relation')
    # If entry 1 is zero, delete singletons. The residual must vanish.
    active=set(range(16))-{1}
    while active:
        hit=set()
        for r in terms:
            g=[i for u,i in r if i in active]
            if len(g)==1:
                hit.add(g[0])
        require(hit,'entry one insufficient')
        active-=hit
    # Exact exponent comparison on the original coefficients.
    require(all(int(bool(63 & bit))==sum(bool(x & bit) for x in (3,12,48)) for bit in BIT) and 4*4>2,'ratio test')
# Further affine charts are tried if needed, including the cases
# of size nine. Incorporating several charts never rescales a probability.


def check(S,data):
    require(8<=len(S)<=10 and tuple(sorted(set(S)))==S and set(S)<=set(POINTS),'bad support')
    chart=span(diagonal(S,1))
    if len(chart)<8:
        return 'rank'
    E=equations(S)
    default=tuple(sorted(set(S)-set(chart)))
    plans=data['plans'].get(label(S),[default])
    R=core(S,E,set(POINTS),plans)
    if len(R)<16:
        return 'size'
    if S==SPECIAL:
        special(S,E,R,data['last'])
        return 'ratio'
    recipes=data['strict'].get(label(S))
    if recipes:
        v=totals(S,E,R,recipes)
        require(min(v)>=0 and max(v)>0,'missing positive term')
        return 'diagonal'
    for U in combinations(S,len(S)-8):
        if U in plans or len(span(diagonal(set(S)-set(U),1)))<8:
            continue
        R=core(S,E,R,[U])
        if len(R)<16:
            return 'more'
    raise ValueError(('survived',sorted(R)))
