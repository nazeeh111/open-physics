"""Certify the qubit weights by Bernstein subdivision and exact arithmetic."""
from fractions import Fraction as F
from math import comb
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from angle import VERTICES, require


def add(*terms):
    coeff = [0]*max(map(len, terms))
    for t in terms:
        for i, u in enumerate(t):
            coeff[i] += u
    return coeff


def scale(k, t):
    return [k*x for x in t]


def prod(p, *args):
    for q in args:
        z = [0]*(len(p)+len(q)-1)
        for i, x in enumerate(p):
            for j, y in enumerate(q):
                z[i+j] += x*y
        p = z
    return p


def bern(p):
    n = len(p)-1
    return [sum(p[k]*F(comb(i, k), comb(n, k)) for k in range(i+1))
            for i in range(n+1)]


def halve(c):
    left, right = [c[0]], [c[-1]]
    while len(c) > 1:
        c = [(a+b)*F(1, 2) for a, b in zip(c[:-1], c[1:])]
        left.append(c[0])
        right.append(c[-1])
    return left, right[::-1]


def prove(neg, pos, level=0):
    if max(neg) <= 0:
        return 1, 0, level
    if min(pos) >= 0:
        return 0, 1, level
    require(level < 15, "undecided interval")
    (a, b, e), (c, d, f) = [prove(x, y, level+1) for x, y in zip(halve(neg), halve(pos))]
    return a+c, b+d, max(e, f)


def verify(u, v):
    a = 1-F(u, 1000)
    b = 1-F(v, 1000)
    h = [F(1, 2*k+1) for k in range(25)]
    d, s = [1, -1], [0, 1]
    p = scale(1-a, prod(d, add(h, [-b])))
    q = scale(1-b, prod(d, add(h, [-a])))
    t = add(scale(a+b, prod(s, add([1], scale(-1, prod(d, h))))),
            scale(-1, prod(s, s, h)), scale(-1, p), scale(-1, q))
    z = add(scale(4, prod(p, q)), scale(-1, prod(t, t)))
    require((len(t), len(z)) == (27, 53), "degree")
    return prove(bern(t), bern(z))


if __name__ == "__main__":
    for first, second in VERTICES:
        print(first, second, verify(first, second))
