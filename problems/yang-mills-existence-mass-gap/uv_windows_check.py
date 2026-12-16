#!/usr/bin/env python3
"""Finite controls for Gaussian windows.

Run with Python 3.11 or later. No numerical estimates on the Wilson measure
are inferred. The Maxwell calculation uses exact rationals with π^-2 per
covariance suppressed. Every matrix in the test is constructed from the
two-point function. Separate controls check the growth of the chamber
weights, the need for support separation and the relative-error induction.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def trace(a):
    return sum(v[i] for i, v in enumerate(a))


def trace_product(*matrices):
    p, *other = matrices
    for m in other:
        p = mul(p, m)
    return trace(p)


def cov(x):
    """The Maxwell curl covariance in the basis μ<ν."""
    s = sum(v*v for v in x)
    h = [[Q(int(i == j)) - 2*a*b/s for j, b in enumerate(x)]
         for i, a in enumerate(x)]
    pairs = list(combinations(range(4), 2))
    return tuple(tuple((h[i][k]*h[j][l] - h[i][l]*h[j][k])/s**2
                       for k, l in pairs) for i, j in pairs)


def scalar4(x, colors):
    """Wick expectation for the sum of squares at four points."""
    def c(i, j):
        return cov(tuple(a-b for a, b in zip(x[i], x[j])))
    p = {(i, j): c(i, j) for i, j in combinations(range(4), 2)}
    a, b, c_, d, e, f = (p[i] for i in combinations(range(4), 2))
    disconnected = sum(trace_product(u, u)*trace_product(v, v)
                       for u, v in ((a, f), (b, e), (c_, d)))
    connected = (trace_product(a, d, f, c_) + trace_product(a, e, f, b)
                 + trace_product(b, d, e, c_))
    # Three partitions with two double edges and three four-cycles.
    return 4*colors**2*disconnected + 16*colors*connected


def shape(e, dirs, R, colors):
    result = 0
    for (i, u), (j, v) in product(enumerate(dirs), repeat=2):
        u = (-u[0], *u[1:])
        x = [tuple(sign*x/2 for x in u) for sign in (-1, 1)]
        x.extend(tuple(R*y+sign*x/2 for x, y in zip(v, e)) for sign in (-1, 1))
        if min(abs(t) for t in e):
            assert all(len(set(t)) == 4 for t in zip(*x))
        result += (-1)**(i+j)*scalar4(x, colors)
    return R**8*result


def leading(e, dirs, colors):
    h = cov(e)
    lead = 0
    for (i, u), (j, v) in product(enumerate(dirs), repeat=2):
        u = (-u[0], *u[1:])
        lead += (-1)**(i+j)*trace_product(cov(u), h, cov(v), h)
    return 32*colors*lead


def maxwell():
    dirs = [tuple(Q(i, 2) for i in x) for x in
            ((1, 1, 1, 1), (1, 1, -1, -1))]
    vals = 0
    for colors in (3, 8):
        for e in ((Q(1), Q(0), Q(0), Q(0)),
                  (Q(1), Q(1, 11), Q(1, 13), Q(1, 17))):
            h = leading(e, dirs, colors)
            assert h > 0
            errs = []
            for R in (16, 32, 64, 128):
                y = shape(e, dirs, R, colors)
                assert y > 0
                errs.append(abs(y/h - 1))
                vals += 1
            assert all(5*b < 2*a for a, b in zip(errs, errs[1:]))
            assert errs[-1] < Q(1, 1000)
            print("Maxwell", colors, "colors, generic", bool(e[1]),
                  "leading", round(float(h), 8), "relative error at 128",
                  format(float(errs[-1]), ".3g"))
    assert leading((Q(1), Q(0), Q(0), Q(0)), [dirs[0]]*2, 3) == 0
    return vals


def prices():
    # Bookkeeping in exponents of b. The o(1) factors are excluded.
    tests = 0
    xi = Q(1, 1_000_000)
    for omega4 in (4, 6, 10, 99):
        k = 160_000+2*omega4
        d = int((k+10)/(xi/5))+11
        assert (xi/5)*(d-9) > k+10
        for omega in (4, d//2+4, 3*d+500):
            init = 6*(256*Q(201, 2)+6)+6+2*omega4
            assert init == 154_410+2*omega4
            for r in (Q(0), xi/5, xi/4, 1, Q(10**9)):
                # r = log_b(a_k/a_m).
                w = d*r-k-omega-1
                w_new = d*r-k+1
                assert w-(d+1)*r < -init-3
                assert w+(init+1)-d*r-r/8 < -omega
                assert w_new+(init+1)-d*r-r/8 < 0
                assert w_new-w == omega+2
                # Using the unreweighted final cost can fail at fixed d.
                if omega >= d//2 and r == xi/4:
                    assert w < 0 < w_new
                tests += 1
    for diameter in (24, 32, 64):
        # A cyclic walk through pairwise separated centers has length at
        # least their count times B^2. A return walk through l radius-B
        # balls has length at most 2(2B+1)l plus the visit detours.
        for marks in range(2, 30):
            lower = Q((marks-1)*diameter**2 - 2*diameter*marks,
                      2*(2*diameter+1))
            assert lower >= Q(marks*diameter, 16)
            tests += 1
    return tests


def propagation():
    # Exact rational control of P(1/R) from its interpolation values.
    def evaluate(data, x):
        s = Q(0)
        for a, y in enumerate(data, 1):
            v = y
            for b in range(1, len(data)+1):
                if b != a:
                    v *= (x-Q(1, b))/(Q(1, a)-Q(1, b))
            s += v
        return s

    rng = Random(20261028)
    cases = 0
    for length in range(1, 8):
        for _ in range(11):
            eta = Q(1, 10**10)
            nodes = [1+eta*Q(rng.randrange(-9, 10), 10)
                     for _ in range(length)]
            vals = [evaluate(nodes, Q(1, 10**10*a)) for a in range(1, length+1)]
            assert all(evaluate(nodes, Q(1, a)) == u
                       for a, u in enumerate(nodes, 1))
            assert min(vals) >= Q(1, 2)
            assert max(abs(y-vals[0]) for y in vals) <= eta*vals[0]
            cases += length
    # Dropping relative control makes a constant tolerance useless.
    assert Q(1, 2**100) < Q(1, 10**12)
    return cases


if __name__ == "__main__":
    print("Wick controls", maxwell())
    print("Weight and separation controls", prices())
    print("Interpolation controls", propagation())

