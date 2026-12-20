#!/usr/bin/env python3
"""Exact checks for Reading a mixed label in the two-copy quantum cloning game.

Use Python 3.10 or later without -O. No third-party packages are required.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import json

LABELS = range(4)
WORDS = tuple(product(LABELS, repeat=2))
SCALE = 10**8
DATA = Path(__file__).with_name("private.json")


def sign(a, b):
    return 1 if a == b or a*b == 0 else -1


def code(*args, fixed=False):
    d = {0: 0} if fixed else {}
    return "".join(str(d.setdefault(a, len(d))) for a in args)


def edge(i, j, a, b):
    def values(i, j, a, b):
        u = 0 if a == i else 1 if a == j else 2
        v = 0 if b == i else 1 if b == j else 3 if u == 2 and a != b else 2
        return str(u) + str(v)
    return min(values(i, j, a, b), values(j, i, b, a))


def read(column):
    data = json.loads(DATA.read_bytes())
    assert list(data) == ["YL", "YR", "XL", "XR", "L", "H", "C"]
    assert [len(r) for r in data.values()] == [7, 3, 6, 3, 11, 11, 51]
    assert all(len(v) == 2 and all(type(x) is int for x in v)
               for r in data.values() for v in r.values())
    return {k: {a: v[column] for a, v in r.items()} for k, r in data.items()}


def cell(t, p, j):
    B = [[0]*32 for _ in range(32)]
    for u, (a, b) in enumerate(WORDS):
        for v, (c, d) in enumerate(WORDS):
            k = min(code(a,b,c,d), code(c,d,a,b))
            phase = sign(p, a^b^c^d)
            B[u][v] = phase*t["L"][k]
            if a^b^c^d == 0:
                h = min(code(j,a,b,c,d), code(j,c,d,a,b))
                B[u+16][v+16] = t["H"][h]
            B[u][v+16] = B[v+16][u] = phase*sign(p,j)*t["C"][code(j,a,b,c,d)]
    return B


def zeroes(t, i, j, a, b, x, right):
    """For X these two entries are in the e basis."""
    k = edge(i,j,a,b)
    common = i^j^a^b == 0
    if not x:
        return (t["YR"][k] if common else 0) if right else t["YL"][k]
    if not common:
        return 0
    h = min(code(i,j,a,b,fixed=True), code(j,i,b,a,fixed=True))
    return t["XR"][k] + (0 if right else t["XL"][h])


def rotated(t, i, j, u, v, x, right):
    """Return four times the entry in the f basis."""
    if not x:
        return 4*zeroes(t,i,j,u,v,x,right)
    return sum(sign(u,a)*sign(v,b)*zeroes(t,i,j,a,b,x,right) for a,b in WORDS)


def slack(t, noisy):
    if noisy:
        s, fee, margin = F(519704,100000), 13, F(31,10000)
    else:
        s, fee, margin = F(51936,10000), 0, F(1,20000)
    p, q = s.numerator, s.denominator
    den = lcm(4*SCALE, q, (p-q)*(p+q), margin.denominator)
    tags = list(product(LABELS, repeat=3))
    rows = [(0, *z) for z in tags]+[(1,i,a,b) for i,a,b in tags if noisy or i == 0]
    C = {(i,j): cell(t,i,j) for i,j in WORDS}
    def unit(x,i,a):
        return sign(i,a) if x else 2*int(i == a)
    def entry(left, right):
        x,i,a,b = left
        y,j,c,d = right
        # The rows contracting the two endpoints have been doubled.
        u, v = unit(x,i,a), unit(x,i,b)
        w, z = unit(y,j,c), unit(y,j,d)
        h = u*w*(b == d) + v*z*(a == c)
        k = h - u*z*(b == c) - v*w*(a == d)
        r = -h*q*(den//(p-q)) + k*q*q*(den//((p-q)*(p+q)))
        if left == right:
            r += p*(den//q) - margin.numerator*(den//margin.denominator)
            r += fee*den*int(x and i != 0)
        if x != y:
            if a == c and b == d:
                r -= 2*den*sign(i,j)
            if x:
                r -= (den//SCALE)*C[i,j][4*c+a][16+4*d+b]
            else:
                r -= (den//SCALE)*C[j,i][4*a+c][16+4*b+d]
        elif i != j:
            if b == d:
                r += (den//(4*SCALE))*rotated(t,i,j,a,c,x,False)
            if a == c:
                r += (den//(4*SCALE))*rotated(t,i,j,b,d,x,True)
        elif x and b == d:
            r -= (den//SCALE)*sum(C[i,0][4*w+a][4*w+c] for w in LABELS)
        elif not x and a == c:
            r -= (den//SCALE)*sum(C[0,i][16+4*b+w][16+4*d+w] for w in LABELS)
        return r
    return [[entry(u,v) for v in rows] for u in rows], den


def positive(M):
    """Bareiss elimination. Each pivot is a leading principal determinant."""
    n = len(M)
    assert n and all(len(r) == n for r in M)
    assert M == list(map(list, zip(*M)))
    B = [r[:] for r in M]
    last = 1
    for k in range(n):
        p = B[k][k]
        assert p > 0, ("nonpositive minor", n, k+1)
        for i in range(k+1,n):
            for j in range(i,n):
                s, t = divmod(p*B[i][j] - B[i][k]*B[k][j], last)
                assert t == 0, ("division", k, i, j)
                B[i][j] = B[j][i] = s
        last = p
    return last


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    for z in (0,1):
        t = read(z)
        d = positive(cell(t,0,0))
        for i,j in WORDS:
            assert positive(cell(t,i,j)) == d
        M, den = slack(t,z)
        value = positive(M)
        print("Column", z+1, "sixteen cells of size 32 and slack of size", len(M))
        print("Slack denominator", den, "determinant bits", value.bit_length())
    assert F(31,130000) > F(1,4200)
    assert (4+F(51936,10000))/16 == F(5746,10000)
    assert (4+F(519704,100000))/16 == F(574815,1000000)
    print("All positive minors and threshold checks passed.")


if __name__ == "__main__":
    main()
