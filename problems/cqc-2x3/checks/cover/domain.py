"""Coverage by closed rectangles and the strict supporting-plane test."""
from fractions import Fraction as F
from functools import cache
from math import isqrt

M = 100_000_000


def need(condition, message):
    if not condition:
        raise ValueError(message)


def series(x, n=23):
    need(0 <= x <= F(1, 3), "atanh argument")
    p, total = x, F(0)
    for i in range(n):
        total += p / (2*i+1)
        p *= x*x
    return total, total + p / ((2*n+1)*(1-x*x))


@cache
def interval(x):
    """Enclose atanh by reducing (1+x)/(1-x) by powers of two."""
    need(0 <= x < 1, "logarithm domain")
    f = (1+x)/(1-x)
    d = 0
    while f >= 2:
        d += 1
        f /= 2
    u = series((f-1)/(f+1))
    t = series(F(1,3))
    return u[0]+d*t[0], u[1]+d*t[1]


@cache
def secant(X, Z):
    """Every interior point weakly northeast of this point passes."""
    if X > Z:
        return secant(Z, X)
    if X <= 0:
        return False
    x, z = F(X,M), F(Z,M)
    if x*x+z*z >= 1:
        return True
    scale = 2**96
    u = F(isqrt((X*X+Z*Z)*scale*scale)//M, scale)
    need(0 < u and u*u <= x*x+z*z, "radial argument")
    lo = interval(u)[0]/u
    hi = ((interval(z)[1]-interval(x)[0])/(z-x) if Z > X else 1/(1-x*x))
    return lo > hi


def sweep(boxes, start=20_000_000, stop=99_950_000, verbose=False):
    """For each horizontal slab take the connected prefix starting at x=0."""
    need(0 < start < stop < M, "requested domain")
    cuts = {start, stop}
    for l, r, a, b in boxes:
        need(0 <= l < r < M and 0 < a < b < M and r*r+b*b < M*M, "box")
        if start < a < stop:
            cuts.add(a)
        if start < b < stop:
            cuts.add(b)
    cuts = sorted(cuts)
    parts = []
    for a, b in zip(cuts, cuts[1:]):
        spans = sorted((l,r) for l,r,s,t in boxes if s <= a and b <= t)
        end = 0
        for l,r in spans:
            if l > end:
                break
            end = max(end, r)
        if end >= b:
            method = "diagonal"
        elif secant(end, a):
            method = "secant"
        else:
            raise ValueError(("missing region", end, a, b))
        parts.append((a,b,end,method))
        if verbose:
            print(a, b, end, method)
    return parts
