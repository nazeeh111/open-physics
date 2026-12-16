#!/usr/bin/env python3
"""Exact checker for sums of squares on Bell-accepted vectors.

Only Python integers and fractions enter the proof. The numerical optimizers,
block decomposition and choice of words do not need to be trusted. Each word
is a pair of tuples. A letter 16*x+p selects a challenge x and Pauli mask p.
The empty word is the identity. All indices start at zero.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import product, permutations
from operator import mul, xor
from pathlib import Path
import gzip
import json
import sys

AXES = [(0,) + p for p in permutations((1, 2, 3))]
GROUP = list(product(AXES, repeat=2))
SWAP = (0, 2, 1, 3)
ALLOWED = ((15, 12, 3, 0), (0, 3, 12, 15))
# Rows and columns indexed by I,X,Y,Z. Entry h gives P_i P_j = i^h P_(i xor j).
PHASE = ((0, 0, 0, 0), (0, 0, 1, 3), (0, 3, 0, 1), (0, 1, 3, 0))
# The extended certificate can generate millions of distinct word pairs.
# Eviction only causes the same integer expression to be evaluated again.
CACHE = lru_cache(maxsize=65536)


def check(test, label):
    if not test:
        raise ValueError(label)


def integer(n):
    check(type(n) is int, "non-integer certificate data")
    return n


def letters(w, player):
    for letter in w:
        x, p = divmod(integer(letter), 16)
        check(0 <= x < 4 and 0 < p and p & ALLOWED[player][x] == p,
              "forbidden Pauli letter")
    return tuple(w)


def checked_row(row):
    x, a, b = row
    check(0 <= integer(x) < 4, "anchor")
    return x, letters(a, 0), letters(b, 1)


@CACHE
def charge(a):
    return reduce(xor, a, 0) % 16


@CACHE
def sign(u, v):
    return (-1) ** sum(int(i != j and i != 0 and j != 0)
                       for i, j in zip(divmod(u, 4), divmod(v, 4)))


@CACHE
def join(a, b):
    # On the same player and challenge the two Pauli phases cancel.
    stack = list(a)
    for u in b:
        if stack and stack[-1] // 16 == u // 16:
            p = stack.pop() ^ u
            if p:
                stack.append(u - u % 16 + p)
        else:
            stack.append(u)
    return tuple(stack)


@CACHE
def relabel(a, p, q):
    return tuple(v - v % 16 + 4*p[v // 4 % 4] + q[v % 4] for v in a)


@CACHE
def copy_swap(a):
    return tuple(16*SWAP[v//16] + 4*(v % 4) + (v // 4 % 4) for v in a)


@CACHE
def player_swap(a):
    return tuple(v ^ 48 for v in a)


def axes(a, b):
    # Assign each new nonidentity axis the next number, independently by slot.
    names = {0: 0}, {0: 0}
    def word(w):
        return tuple((u & 48) + 4*names[0].setdefault((u >> 2) & 3, len(names[0]))
                     + names[1].setdefault(u & 3, len(names[1])) for u in w)
    return word(a), word(b)


@lru_cache(maxsize=262144)
def orbit(x, y, a, b):
    flip = sign(charge(a), charge(b))
    opts = []
    for i, j, u, v, s in [(x, y, a, b, 1),
                           (3-x, 3-y, player_swap(b), player_swap(a), flip)]:
        for r, t, c, d in [(i, j, u, v), (SWAP[i], SWAP[j], copy_swap(u), copy_swap(v))]:
            opts.append(((r, t, *axes(c, d)), s))
            opts.append(((t, r, *axes(c[::-1], d[::-1])), s*flip))
    k, s = min(opts)
    return (None, 0) if (k, -s) in opts else (k, s)


def moment(x, y, a, b):
    """Canonical real moment of <g_x,A(a)B(b)g_y> including boundary actions."""
    if a and a[0] // 16 == x:
        a = a[1:]
    if b and b[-1] // 16 == y:
        b = b[:-1]
    s = 1
    if a and a[-1] // 16 == y:
        s *= sign(a[-1] % 16, charge(b))
        a = a[:-1]
    if b and b[0] // 16 == x:
        s *= sign(charge(a), b[0] % 16)
        b = b[1:]
    if x == y and ((not a and charge(b) & ALLOWED[0][x]) or
                   (not b and charge(a) & ALLOWED[1][x])):
        return None, 0
    tag, t = orbit(x, y, *axes(a, b))
    return tag, s*t


@lru_cache(maxsize=8192)
def entry(left, right):
    x, a, b = left
    y, c, d = right
    e, f = join(a[::-1], c), join(b[::-1], d)
    k, s = moment(x, y, e, f)
    return k, s * sign(charge(b), charge(e))


def weight(code, p):
    if code == 0:
        return 1
    if code == 1:
        return 3*int(p[1] == 1) - 1
    if code == 2:
        return int(p[2] == 1) - int(p[3] == 1)
    check(code == 3, "unknown orbit weight")
    return (-1)**sum(p[i] > p[j] for i in range(1, 4) for j in range(i+1, 4))


@CACHE
def correl(f, h):
    return {p: sum(weight(f, q) * weight(h, tuple(q[i] for i in p)) for q in AXES)
            for p in AXES}


@CACHE
def relative_orbit(v, u1, u2, v1, v2):
    # Average inner products by rotating the left argument back to its representative.
    x, a, b = v
    w = Counter()
    for p, q in GROUP:
        k = correl(u1, v1)[p] * correl(u2, v2)[q]
        if k:
            w[(x, relabel(a, p, q), relabel(b, p, q))] += k
    return tuple((v, k) for v, k in w.items() if k)


def squares(out, block):
    desc, matrix = block
    rows = []
    for v, f, g in desc:
        rows.append((checked_row(v), integer(f), integer(g)))
    check(len(rows) == len(matrix) > 0, "Gram factor height")
    rank = len(matrix[0])
    for a in matrix:
        check(len(a) == rank and all(type(n) is int for n in a), "Gram factor row")
    for i, (u, i1, i2) in enumerate(rows):
        if len(rows) > 1000 and i % 128 == 0:
            print("square rows", i, "of", len(rows), flush=True)
        for j in range(i+1):
            v, j1, j2 = rows[j]
            d = sum(map(mul, matrix[i], matrix[j]))
            if d == 0:
                continue
            d *= 4 if i == j else 8
            for t, m in relative_orbit(v, i1, i2, j1, j2):
                k, s = entry(u, t)
                if s:
                    out[k] += s*m*d


def rotation_phase(w, place):
    tag = phase = 0
    for v in w:
        u = v // place % 4
        phase -= PHASE[tag][u]
        tag ^= u
    return phase % 4


def derivatives(key):
    """Relations from the infinitesimal rotation X -> Y, Y -> -X.

    Only complete Pauli monomials occur. The leading integer records the
    conjugated referee Pauli. One single-coordinate axis is replaced to get
    a parent, then every factor is differentiated in turn.
    """
    x, y, a, b = key
    original = [charge(a+b), *a, *b]
    for place in [4, 1]:
        for j, u in enumerate(original):
            if u // place % 4 not in [1, 2]:
                continue
            parent = original.copy()
            parent[j] ^= place * 3
            h0 = None
            row = Counter()
            for i, v in enumerate(parent):
                dig = v // place % 4
                if dig not in [1, 2]:
                    continue
                term = parent.copy()
                term[i] ^= place * 3
                w = tuple(term[1:])
                check(charge(w) == term[0], "referee label")
                e = rotation_phase(w, place)
                if h0 is None:
                    h0 = e
                check((e-h0) % 2 == 0, "phase")
                t, s = moment(x, y, w[:len(a)], w[len(a):])
                if s:
                    row[t] += (3-2*dig)*s*(1 if e == h0 else -1)
            rel = {k: v for k, v in row.items() if v}
            if rel:
                yield rel


def eliminate(out, tags):
    """Use homogeneous equations only. No consistency, independence or rank assumption."""
    ids = {k: i for i, k in enumerate(tags)}
    check(len(ids) == len(tags), "duplicate pivot order")
    pivots = {}
    for k in tags:
        for rel in derivatives(k):
            if not all(j in ids for j in rel):
                continue
            row = {ids[j]: Fraction(z) for j, z in rel.items()}
            while row:
                p = max(row)
                r = row.pop(p)
                if p not in pivots:
                    pivots[p] = {j: -z/r for j, z in row.items()}
                    break
                for j, t in pivots[p].items():
                    row[j] = row.get(j, 0) + r*t
                    if not row[j]:
                        del row[j]
    for p in sorted(pivots, reverse=True):
        v = out.pop(tags[p], 0)
        for j, z in pivots[p].items():
            out[tags[j]] += v*z
    return len(pivots)


def checked_key(item):
    x, y, a, b = item
    check(0 <= integer(x) < 4 and 0 <= integer(y) < 4, "anchors")
    a, b = letters(a, 0), letters(b, 1)
    check(all(u // 16 != v // 16 for w in (a,b) for u,v in zip(w,w[1:])), "unreduced")
    k = x, y, a, b
    check(moment(x, y, a, b) == (k, 1), "moment label")
    return k


def verify(cert):
    scale = integer(cert['scale'])
    check(scale > 0, "scale")
    tags = [checked_key(k) for k in cert["labels"]]
    out = Counter()
    for x, y in product(range(4), repeat=2):
        k, s = moment(x, y, (), ())
        out[k] += scale**2*s
    for n, block in enumerate(cert['squares']):
        squares(out, block)
        print("checked block", n+1, "terms", len(out), flush=True)
    rank = eliminate(out, tags)
    a, b = [out.pop((i, i, (), ()), 0) for i in range(2)]
    rem = sum(map(abs, out.values()))
    upper = Fraction(max(a, b) + rem, 8*scale**2)
    print("rotation pivots", rank)
    print("endpoint and split coefficients", a, b)
    print("absolute residual", rem)
    print("upper", upper)
    return upper


if __name__ == '__main__':
    with gzip.open(sys.argv[1], 'rt', encoding='ascii') as fp:
        upper = verify(json.load(fp))
    print("decimal display only", float(upper))
