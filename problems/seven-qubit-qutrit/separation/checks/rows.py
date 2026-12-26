"""Exact support exclusions by matrix units. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd

BIT = tuple(1 << i for i in range(7))
PAIR = tuple(a | b for a, b in combinations(BIT, 2))
MASK = (0,) + BIT + PAIR
EXCEPTION = (0,7,25,30,106,109,115,116)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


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


def basis(S):
    return set(span(diagonal(S, 1)))


def possible(S, B):
    # Necessary zeros from missing pair outcomes and the affine hull.
    R = set(range(128))
    for p in PAIR:
        cells = {x&p for x in S}
        R = {t for t in R if (t&p) in cells}
    if len(B) < 8:
        R = {t for t in R if len(basis(B|{t})) == len(B)}
    return R


def shrink(E, R, B, r):
    while len(R) >= 2*r:
        A = [{(t, 0 if x in B else x+1): 1 for x,t in row if t in R}
             for row in E]
        gone = {t for t,_ in units(A)}
        if not gone:
            gone = units(diagonal(R))
        if not gone:
            break
        R = R - gone
    return R


def reason(S, R, r):
    if len(R) < 2*r:
        return 'dimension'
    for p in PAIR:
        if {x&p for x in S} - {t&p for t in R}:
            return 'cell'
    if units(diagonal(set(S)|R)) & (set(S)-R):
        return 'diagonal'
    return None


def exceptional(S, R, E):
    A = {x^96 for x in S}
    B = {x^1 for x in A}
    require(S == EXCEPTION and R == A|B and not A&B, 'exceptional set')
    require(len(basis(S)) == 7, 'affine rank')
    # The diagonal constraints for a traceless entry have precisely
    # two free coordinates. Exhibit an independent basis of the kernel.
    rows = list(diagonal(R))
    require(len(span(rows)) == 14, 'diagonal rank')
    for flag in (0, 64):
        for row in rows:
            require(sum(1 if t in A else -1 for t in row if t&64 == flag) == 0,
                    'sign pattern')
    # The two-term equation joins the positive groups.
    require(any({(x,t) for x,t in row if t in R} == {(0,10),(116,126)}
                for row in E), 'link')
    require({10,126} <= A and 10&64 != 126&64, 'link signs')
    # Cross equations between the two companions on A and B.
    rows = [{x:1 for x,t in row if t in B}
            for row in equations(A) if row[0][0]^row[0][1] == 1]
    require(len(span(rows)) == 8, 'one-bit rank')


def exclude(S):
    V = basis(S)
    r = len(V)
    E = equations(S)
    R = possible(S, V)
    # The first pass keeps every product separate. On the second
    # pass, identify the amplitudes in a single affine basis.
    def choices():
        yield set()
        yield V
        if len(S) == 14:
            yield {0,7,25,30,42,45,52,76}
    for B in choices():
        if B and (not B <= set(S) or len(B) != r or len(basis(B)) != r):
            continue
        R = shrink(E, R, B, r)
        how = reason(S, R, r)
        if how is not None:
            return how
    exceptional(S, R, E)
    return 'exceptional'
