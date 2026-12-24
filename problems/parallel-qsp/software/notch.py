#!/usr/bin/env python3
"""All-degree dual certificates for a family of two-thread quadratic filters.

This audit has no imports from the optimizers. Prices are vectors in
the basis 1, sqrt(2), sqrt(3), sqrt(5). Intervals are outward rational.
"""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt, prod


RAD = (1, 2, 3, 5)
ONE = (1, 0, 0, 0)
ZERO = (0, 0, 0, 0)


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def combine(*pairs):
    return tuple(sum(c*v[i] for c, v in pairs) for i in range(len(RAD)))


def enclose(a):
    unit = 10**15
    p = isqrt(a*unit**2)
    return Q(p, unit), Q(p+int(p*p != a*unit**2), unit)


def bounds(v):
    lo = hi = 0
    for c, a in zip(v, RAD):
        x, y = enclose(a)
        lo += min(c*x, c*y)
        hi += max(c*x, c*y)
    return lo, hi


def depth(word):
    s = {0}
    for j in word:
        s |= {i+j for i in s}
    return min(max(i, sum(word)-i) for i in s)


def radical(d):
    for j, a in enumerate(RAD):
        m = isqrt((d+1)//a)
        if m*m*a == d+1:
            return tuple(m*int(i == j) for i in range(len(RAD)))
    return None


def at_most(v, d):
    # Compare with sqrt(1+d), allowing equality in the basis.
    return v == radical(d) or bounds(v)[1] <= enclose(d+1)[0]


def entries(weighted):
    if not weighted:
        return [(Q(x, 675), 0, 0, 0) for x in [-675, 1121, 1725, -363, 525]]
    y4 = (1, 0, 0, 2)
    y2 = (Q(1, 2), 0, 2, Q(-1, 2))
    y1 = combine((1, (Q(3, 4), 2, 0, 0)), (Q(-1, 4), y2))
    y3 = combine((1, (Q(7, 4), 0, 8, 0)), (-3, y1), (-2, y2), (Q(-1, 4), y4))
    return [(-1, 0, 0, 0), y1, y2, y3, y4]


def convolve(row, a):
    # The input support is centered. Extend by exact zeros on both sides.
    padded = [ZERO]*(2*a)+row+[ZERO]*(2*a)
    return [combine((Q(1, 4), x), (Q(1, 2), y), (Q(1, 4), z))
            for x, y, z in zip(padded, padded[a:], padded[2*a:])]


def initial(y):
    g = [combine((1, ONE), (1, v)) for v in y]
    return g[:0:-1]+g


def dual(weighted, y):
    # Shifted row g=y+1 is nonnegative, supported in [-4,4].
    row = initial(y)
    require(all(bounds(x)[0] >= 0 for x in row), "lower tail")
    # A letter >=9 gives three disjoint translates. Apply that letter first.
    require(all(at_most(combine((Q(1, 2), x), (-1, ONE)), 9 if weighted else 0)
                for x in row), "large letter")
    visits = Counter()

    def visit(g, w):
        visits[len(w)] += 1
        d = depth(w) if weighted else 0
        mid = combine((1, g[len(g)//2]), (-1, ONE))
        require(at_most(mid, d), "word violation "+repr(w))
        low = max(d, sum(w)//2+1) if weighted else 0
        if all(at_most(combine((1, v), (-1, ONE)), low) for v in g):
            return
        for a in range(1, (w[-1] if w else 8)+1):
            visit(convolve(g, a), w+(a,))
    visit(row, ())
    return tuple(visits[i] for i in range(max(visits)+1))


def mixture(t, weighted):
    if weighted:
        f = (t-3*t**2+t**3)/2
        return {(): t**4-2*t**3-f, (1, 1): 8*t**3, (1, 1, 2): 8*t,
                (2, 2): 1-2*t-4*f, (4,): f}
    a = Q(2048, 75)*t**3
    b = 8*t-Q(96, 5)*t**3
    f = (6*t**2-2*t-Q(56, 15)*t**3)/9
    return {(): t**4-Q(4, 5)*t**3, (1,)*5: a, (1, 1, 2): b,
            (2, 2): 1-5*a/32-b/4+24*f, (2, 2, 2): -16*f, (5,): -a/256, (6,): f}


def word_value(w, x):
    v = 1
    for j in w:
        a, b = Q(1), x
        for _ in range(j):
            a, b = b, 2*x*b-a
        v *= a*a
    return v


def primal(weighted, y):
    # Equalities at five t and thirteen x prove the full bivariate
    # identity since the coordinate degrees are <=4 and <=12.
    for i in range(5):
        t = Q(i, 36)
        mix = mixture(t, weighted)
        for j in range(-6, 7):
            x = Q(j, 6)
            left = sum(c*word_value(w, x) for w, c in mix.items())
            require(left == (2*x*x-1+t)**4, "identity")
        for w, c in mix.items():
            if not c:
                continue
            g = initial(y)
            for a in w:
                g = convolve(g, a)
            v = combine((1, g[len(g)//2]), (-1, ONE))
            price = radical(depth(w) if weighted else 0)
            require(combine((1 if c > 0 else -1, v)) == price, "support equality")
    t = Q(1, 9)
    return combine(*[(abs(c)/(1+t)**4, radical(depth(w) if weighted else 0))
                     for w, c in mixture(t, weighted).items()])


def serial():
    # The odd component of a degree-2d bounded response has degree <=2d-1.
    u = [Q(i, 30) for i in (5, 15, 16, 28, 30)]
    w = [Q(i, 1000) for i in (18, -39, -27, -476, 1889)]
    tv = []
    for d, knots in enumerate([(30,), (15, 30), (9, 24, 30), (7, 26, 27, 30)], 1):
        z = [Q(i, 30) for i in knots]
        a = [sum(c*x/y*prod((x*x-b*b)/(y*y-b*b) for b in z if b != y)
                 for c, x in zip(w, u)) for y in z]
        for j in range(1, 2*d, 2):
            require(sum(c*x**j for c, x in zip(w, u)) == sum(c*x**j for c, x in zip(a, z)),
                    "serial moments")
        tv.append(sum(map(abs, a)))
    tv.append(sum(map(abs, w)))
    require(all(v*v <= d+1 for d, v in enumerate(tv, 1)), "serial price")
    # Bernstein coefficients as the response moves from T_2 to (9 x^2-4)/5.
    values = [sum(c*x*(2*x*x-1)**(4-i)*((9*x*x-4)/5)**i for c, x in zip(w, u))
              for i in range(5)]
    require(min(values) > Q(347, 200), "serial separation")
    return tv, values


def audit():
    answers = []
    for weighted in [False, True]:
        y = entries(weighted)
        sizes = dual(weighted, y)
        value = primal(weighted, y)
        answers.append((sizes, value, bounds(value)))
    require(answers[0][2] == (Q(383917, 375000),)*2, "amplitude")
    require(answers[1][1] == tuple(Q(i, 20000) for i in (529, 144, 19890, 495)), "price")
    return answers, serial()


if __name__ == "__main__":
    ((u, a, _), (v, b, (lo, hi))), (tv, rows) = audit()
    print("Unweighted visits", u, "amplitude", a[0])
    print("Weighted visits", v, "cost bounds", lo*lo, hi*hi)
    print("Serial interpolation norms", *tv)
    print("Serial objective lower bound", min(rows)**2)
