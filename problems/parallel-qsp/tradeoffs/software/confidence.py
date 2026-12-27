"""Rational confidence set for the nonlinear trace estimator.

The input is an aggregate record from three independent batches in the ideal
cyclic measurement model. This module never uses a spectrum, a seed or NumPy.
It certifies a confidence PROCEDURE, not the randomness of any observed data.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path
import argparse
import check
from check import insist, nat, rational

UNIT = 1 << 55


def up_sqrt(x):
    insist(x >= 0, "negative radicand")
    n = isqrt((x*UNIT**2)//1)
    return Q(n+int(n*n*x.denominator < x.numerator*UNIT**2), UNIT)


@lru_cache(maxsize=1)
def pi_approximation():
    # Machin's identity with alternating-series remainder.
    def a(x):
        return sum(Q((-1)**i, (2*i+1)*x**(2*i+1)) for i in range(16))
    p = Q(3141592653589793, 10**15)
    insist(abs(16*a(5)-4*a(239)-p)+Q(20, 33*5**33) < Q(1, 10**15), "pi interval")
    return p


@lru_cache(maxsize=1024)
def cosines(size):
    """Each value has error below 2e-15, including dyadic rounding."""
    pi = pi_approximation()
    insist(Q(16, 5)**32/factorial(32) < Q(1, 10**16), "cosine Taylor tail")
    ans = []
    for i in range(size//2+1):
        x = 2*pi*i/size
        y = Q(1)
        for j in range(30, 0, -2):
            y = 1-y*x*x/(j*(j-1))
        ans.append(Q(round(y*UNIT), UNIT))
    return [ans[min(i, size-i)] for i in range(size)]


def aggregate(raw):
    k, q = nat(raw["k"], 4), nat(raw["q"], 1)
    m, L = k//2, 4*q+1
    means, vectors = [], []
    for row, size in zip(("mass", "pointer", "gap"), (0, L, 2)):
        rec = raw[row]
        n, pos = nat(rec["rounds"], 1), nat(rec["positive_signs"])
        insist(pos <= n, "invalid signs")
        means.append((n, Q(2*pos-n, n)))
        if size:
            p, minus = rec["plus"], rec["minus"]
            for counts, trials in ((p, pos), (minus, n-pos)):
                insist(len(counts) == size and sum(map(nat, counts)) == m*trials,
                        "inconsistent slot histogram")
            vectors.append([Q(a-b, n*m) for a, b in zip(p, minus)])
    c = cosines(L)
    y = [sum(c[i*l % L]*a for i, a in enumerate(vectors[0]))*Q(2*q, 2*q-l)
         for l in range(1, q+1)]
    return k, q, means, y, 2*vectors[1][1]


def tail(lo, degree):
    """Largest contribution of powers of the non-leading eigenvalues."""
    s = 1-lo
    return min(s**degree, Q(1, 1 << (degree-2))*s**2)


def low_high(n, c, radius, max_x):
    """Polynomial enclosure by Markov and the angular derivative bound."""
    if not n:
        return Q(1), Q(1)
    y = at(n, c)
    a = min(n*n, n*up_sqrt(1/(1-max_x*max_x))) if max_x < 1 else n*n
    return max(-1, y-a*radius), min(1, y+a*radius)


def at(n, x):
    """Fast exact T_n at a rational point by simultaneous doubling."""
    u, v = Q(1), x
    for bit in bin(n)[2:]:
        odd = 2*u*v-x
        u, v = (odd, 2*v*v-1) if bit == "1" else (2*u*u-1, odd)
    return u


def distance(x, y):
    return max(Q(0), x[0]-y[1], y[0]-x[1])


def product_interval(a, b):
    v = [x*y for x in a for y in b]
    return min(v), max(v)


def certified(raw, tolerance=Q(1, 2048), depth=42):
    """Return [lower,upper] with coverage >= 1 - failure under the model.

    The statistical event is at the single true top eigenvalue. Bisection
    never discards a whole subinterval unless a necessary condition fails.
    All stopping tolerances enlarge the returned set, possibly substantially.
    """
    k, q, means, y, z = aggregate(raw)
    m, failure = k//2, rational(raw["failure"])
    insist(0 < failure < 1 and tolerance > 0, "precision parameters")
    coeffs = {}
    for j, v in raw["chebyshev"]:
        insist(nat(j) <= 2*k*q and j not in coeffs, "target degree or repeated frequency")
        coeffs[j] = rational(v)
    insist(coeffs and sum(map(abs, coeffs.values())) <= 1, "need Chebyshev l1 at most one")
    factor = 5/failure
    _, (ny, vy), (nz, vz) = means

    def sign_error(a, count, size):
        return tail(a, size)+up_sqrt(factor*(1-a**(2*size))/count)

    def feasible(a, b):
        for (count, value), size in zip(means, (k, m, m)):
            if distance((a**size, b**size), (value, value)) > sign_error(a, count, size):
                return False
        c, r = (a+b)/2, (b-a)/2
        e, s = 2*tail(a, m), 1-a
        L, U = low_high(q, c, r, b)
        g = (1-U, 1-L)
        gap = distance(product_interval(g, (vz, vz)), (z, z))
        if gap > e+up_sqrt(factor*((2*g[1]+4*s)/m+4*s*s)/nz):
            return False
        residual = Q(0)
        bound = (e+up_sqrt(factor*(Q(4, m)+4*s*s)/ny)+Q(4, 10**15))**2*q
        for j, meas in enumerate(y, 1):
            x = product_interval(low_high(j, c, r, b), (vy, vy))
            residual += distance(x, (meas, meas))**2
            if residual > bound:
                return False
        return True

    def target(a, b):
        c, r = (a+b)/2, (b-a)/2
        L, U = 0, 0
        for j, coeff in coeffs.items():
            x = product_interval(low_high(j, c, r, b), (coeff, coeff))
            L, U = L+x[0], U+x[1]
        L, U = product_interval((L, U), (a**k, b**k))
        err = tail(a, k)
        return max(-1, L-err), min(1, U+err)

    lo, hi, nodes = Q(2), Q(-2), 0
    stack = [(Q(0), Q(1), 0)]
    while stack:
        a, b, d = stack.pop()
        nodes += 1
        if nodes > 200000:
            return Q(-1), Q(1), nodes
        if not feasible(a, b):
            continue
        lower, upper = target(a, b)
        if lower >= lo and upper <= hi:
            continue
        if d >= depth or upper-lower <= tolerance+2*tail(a, k):
            lo, hi = min(lo, lower), max(hi, upper)
        else:
            c = (a+b)/2
            stack.extend(((a, c, d+1), (c, b, d+1)))
    if lo > hi:
        return Q(-1), Q(1), nodes
    return Q(lo), Q(hi), nodes


def outward(lo, hi, scale=10**9):
    return Q((lo*scale)//1, scale), Q(-((-hi*scale)//1), scale)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    args = parser.parse_args()
    proof = check.load(args.record)
    lo, hi, nodes = certified(proof)
    print("interval", *outward(lo, hi), "failure <=", proof["failure"], "nodes", nodes)
