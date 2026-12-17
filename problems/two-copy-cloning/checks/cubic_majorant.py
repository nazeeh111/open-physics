#!/usr/bin/env python3
"""A cubic polynomial cannot always replace the mixed resolvent.
Only exact integer and fraction operations are used.
"""
from fractions import Fraction as F
from itertools import product

B = range(2)
S = range(4)
ZERO = (0, 0)
ONE = (1, 0)
STAR = 35  # coordinates in Q[sqrt(-35)]
LIMIT = F(3248311, 625000)


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def times(x, y):
    return x[0]*y[0] - STAR*x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def star(x):
    return x[0], -x[1]


def scale(x, a):
    return x[0]*a, x[1]*a


def total(terms):
    x = ZERO
    for y in terms:
        x = plus(x, y)
    return x


def inner(x, y):
    return total(times(star(a), b) for a, b in zip(x, y, strict=True))


def apply(cols, v):
    return [total(times(q, x) for q, x in zip(row, v, strict=True))
            for row in zip(*cols, strict=True)]


def adjoint(cols, v):
    return [inner(c, v) for c in cols]


def permute(a):
    return 2*(a % 2) + a//2


def swap_gate():
    # Return columns of T for z=(19+3 sqrt(-35))/26.
    def el(a, b):
        base = int(a == b)
        sw = int(permute(a) == b)
        return F(26*(base-sw)+19*(base+sw), 52), F(3*(base+sw), 52)
    u = [[el(a, b) for b in S] for a in S]
    for a, b in product(S, S):
        check(inner(u[a], u[b]) == (int(a == b), 0), "partial swap")
    return u


def injections(k, gates):
    # Twice each Bell insertion, in the physical order (R,A,B).
    n = 4*k
    free = range(4*k*k)
    end0, end3, mid1, mid2 = [], [], [], []
    a, b, c, d = gates
    for t in free:
        x, y = divmod(t, 2*k)
        z, v = divmod(t, n)
        h, f = divmod(t, k)
        cols = [[], [], [], []]
        for i, j, l, r in product(B, B, range(n), range(n)):
            ij = 2*i+j
            cols[0].append((int(l == ij*k+z and r == v), 0))
            cols[1].append((int(l == h and r == ij*k+f), 0))
            cols[2].append(times(a[2*k*i+x][l], b[2*k*j+y][r]))
            cols[3].append(times(c[2*k*j+x][l], d[2*k*i+y][r]))
        for dest, col in zip([end0, end3, mid1, mid2], cols):
            dest.append(col)
    for block in [end0, end3, mid1, mid2]:
        for i, v in enumerate(block):
            for j in range(i+1):
                check(inner(v, block[j]) == (4*int(i == j), 0), "column Gram")
    return end0, end3, mid1, mid2


def moments(inserts, endpoint):
    a, b, c, d = inserts
    u, v = endpoint
    check(plus(inner(u, u), inner(v, v)) == ONE, "endpoint norm")
    e = apply(a, u)
    f = apply(b, v)
    check(plus(inner(e, f), inner(f, e)) == ONE, "endpoint exchange")
    y = list(map(plus, e, f))
    l, r = adjoint(c, y), adjoint(d, y)
    x, z = l, r
    seq = []
    for j in range(4):
        p = plus(inner(l, x), inner(r, z))
        check(p[1] == 0, "nonreal moment")
        seq.append(F(p[0]))
        if j < 3:
            x, z = adjoint(c, apply(d, z)), adjoint(d, apply(c, x))
    return seq


def cycle():
    a = [0, 3, 5, 1, 4, 7, 2, 6]
    b = [2*permute(i//2) + i % 2 for i in a]
    def gate(p):
        return [[(int(x == y), 0) for y in range(8)] for x in p]
    rows = injections(2, (gate(a), gate(b), gate(b), gate(a)))
    y = [scale(ONE, F(int(i == 0 or i == 15), 2)) for i in range(16)]
    ans = moments(rows, (y, y))
    check(ans == [16, 16, 48, 80], "cycle moments")
    return ans


def swaps():
    a = swap_gate()
    b = [a[permute(i)] for i in S]
    c = [list(map(star, x)) for x in b]
    d = [list(map(star, x)) for x in a]
    rows = injections(1, (a, b, c, d))
    y = [scale(ONE, F(p, 2)) for p in [0, 1, -1, 0]]
    ans = moments(rows, (y, y))
    x = F(19, 26)
    u = 10+6*x
    v = 16+24*x-18*x**3-6*x**4
    w = 4-3*x**4
    check(ans == [u, v, u*w, v*w], "swap moments")
    # M^2 b = w b follows from direct application as well.
    a, b, c, d = rows
    z = list(map(plus, apply(a, y), apply(b, y)))
    for c1, d1 in [(c, d), (d, c)]:
        left = adjoint(c1, z)
        after = adjoint(c1, apply(d1, adjoint(d1, apply(c1, left))))
        check(after == [scale(i, w) for i in left], "two mixed applications")
    s = F(5197, 1000)
    check(1 + (s*u+v)/(s*s-w) < F(518, 100), "true inverse")
    return ans


def rule(m):
    a, b, c, d = m
    t = (4*b-d)/(4*a-c)
    r = (4*a-c)/(4-t*t)
    u = (2*(a-r)+b-r*t)/4
    l = a-r-u
    check(-2 < t < 2 and min(l, r, u) > 0, "positive quadrature")
    for j, p in enumerate(m):
        check(l*(-2)**j+r*t**j+u*2**j == p, "moment")
    return [(-2, l), (t, r), (2, u)]


def spectrum():
    # With a spectator qubit on each side, the two mixed inverse
    # isometries on Bob differ by diag(z, conjugate(z)) on the first bit.
    # This checks the coefficient of Re(z) in the off-diagonal block.
    ident = [[(int(u == v), 0) for v in S] for u in S]
    _, _, a, b = injections(1, (ident, ident, ident, ident))
    alt = [[scale(v, 1 if r//32 == 0 else -1) for r, v in enumerate(col)]
           for col in b]  # 16 Bob/Alice addresses per referee word
    for i, j in product(S, S):
        check(inner(a[i], b[j]) == (2*int(i == j), 0), "identical slots")
        check(inner(a[i], alt[j]) == ZERO, "opposite phases")


def main():
    spectrum()
    old = cycle()
    small = swaps()
    both = [(13*x+3*y)/16 for x, y in zip(old, small)]
    nodes = rule(both)
    check(nodes[1][0] == F(-15071056880441, 25572963066872), "inner node")
    print("Combined moments", *both)
    for x, w in nodes:
        print("Node", x, "weight", w)
    def excess(s):
        return 1+sum(w/(s-x) for x, w in nodes)-s
    gap = excess(LIMIT)
    lo = F(5748311028868447, 10**16)
    hi = lo+F(1, 10**16)
    check(excess(16*lo-4) > 0 > excess(16*hi-4), "score crossing")
    print("Score comparison changes sign between", lo, "and", hi)
    check(gap == F(4475926280820576376061780471228323,
                   44168609527017835129494669703749066875000), "printed fraction")
    check(gap > F(1, 10**7), "strict separation")
    check((4+LIMIT)/16 == F(5748311, 10**7), "score scale")
    print("Excess at threshold", gap)
    print("Rules out a cubic upper polynomial through 5748311/10000000")
    try:
        rule([both[0], both[1], both[2], 10*both[3]])
    except ValueError:
        print("Rejected a changed third moment")
    else:
        raise ValueError("negative control")


if __name__ == "__main__":
    main()
