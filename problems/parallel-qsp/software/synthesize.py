#!/usr/bin/env python3
"""Prepare rational SU(2) gate sequences. The independent Laurent replay decides acceptance."""
import argparse
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path

from algebra import aberth, cmul
from rotations import discrepancy
from solve import save
from verify import read, require

SHRINK = 1-Q(1, 2**40)
LIMIT = Q(1, 2**70)


def nearest(a, b):
    return (a+b//2)//b


def response(factor, shrink, s):
    """Coefficients of z^m F((z+1/z)/2), compressing even powers for definite parity."""
    degree = factor["degree"]
    stride = 2 if factor["definite_parity"] else 1
    v = [[Q(0), Q(0)] for _ in range(2*degree//stride+1)]
    for i, pair in enumerate(factor["coefficients"]):
        for j in range(i+1):
            t = (degree+2*j-i)//stride
            for u, x in enumerate(pair):
                v[t][u] += Q(x)*shrink*Q(comb(i, j), 1 << i)
    return [tuple(round(x*s) for x in pair) for pair in v]


def complement(p, bits, phase):
    """Propose a Fejer-Riesz factor by selecting the roots in the open disk."""
    s = 1 << bits
    n = len(p)-1
    # p is palindromic. Its autocorrelation has zero imaginary part.
    a = [-sum(x*u+y*v for (x, y), (u, v) in zip(p, p[i:])) for i in range(n+1)]
    a[0] += s*s
    if a[0] <= 0 or (n and not a[-1]):
        raise ArithmeticError("precision loss in the complement")
    f = a[:0:-1]+a
    roots = [r for r in aberth(f, bits, phase) if r[0]**2+r[1]**2 < s*s]
    if len(roots) != n:
        raise ArithmeticError("unresolved spectral factor")
    q = [(s, 0)]
    for root in roots:
        v = [(0, 0)]+q
        for j, c in enumerate(q):
            x, y = cmul(root, c)
            v[j] = v[j][0]-nearest(x, s), v[j][1]-nearest(y, s)
        q = v
    scale = isqrt(a[0]*s*s//sum(x*x+y*y for x, y in q))
    return [tuple(nearest(u*scale, s) for u in r) for r in q]


def gate(vec, bits):
    """Stereographic rounding on the real unit 3-sphere gives exact unitarity."""
    m = max(range(4), key=lambda j: abs(vec[j]))
    norm = isqrt(sum(u*u for u in vec))
    if not norm:
        raise ArithmeticError("zero rotation pivot")
    scale = 1 << bits
    w = [nearest(scale*u, norm+abs(vec[m])) for u in vec]
    w[m] = 0
    r = sum(v*v for v in w)
    result = [2*scale*t for t in w]
    result[m] = (1 if vec[m] >= 0 else -1)*(scale**2-r)
    return result+[scale**2+r]


def peel(p, q, bits):
    """Remove the last gate and delay. The two discarded coefficients should vanish."""
    gates = []
    while True:
        g = gate(p[-1]+q[-1], bits)
        gates.append(g)
        if len(p) == 1:
            return gates[::-1]
        a, b, c, d, den = g
        def dot(x, y, u, v):
            ar, ai = cmul(x, u)
            br, bi = cmul(y, v)
            return nearest(ar+br, den), nearest(ai+bi, den)
        p, q = ([dot((a, -b), (c, -d), u, v) for u, v in zip(p[1:], q[1:])],
                [dot((-c, -d), (a, b), u, v) for u, v in zip(p[:-1], q[:-1])])


def synthesize(factor):
    for bits, phase in ((180, 0.31), (320, 0.17), (640, 0.41)):
        try:
            p = response(factor, SHRINK, 1 << bits)
            q = complement(p, bits, phase)
            gates = peel(p, q, bits-60)
            if discrepancy(factor, gates, SHRINK) < LIMIT:
                return gates
        except ArithmeticError:
            continue
    raise ArithmeticError("no sufficiently accurate circuit found")


def build(responses):
    require(responses["format"] == "pqsp-responses-1", "wrong response format")
    return dict(format="pqsp-rotations-1", shrink=str(SHRINK),
                gates=[synthesize(f) for f in responses["factors"]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="bounded responses JSON")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("choose a fresh output")
    rec = build(read(args.input))
    save(rec, args.output)
    require(read(args.output) == rec, "gate readback mismatch")
    print("SU(2) gates by thread", *map(len, rec["gates"]))


if __name__ == "__main__":
    main()
