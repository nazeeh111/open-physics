"""Independent rational polynomial checks, without reading the search code.

Run python3 -BSO dual.py.  All coefficient comparisons are exact.
Variable for q >= 3: z=(1-x)/x. For q = 2: x is the leading atom.
"""

from fractions import Fraction as F
from functools import cache
from math import comb, isqrt, prod


def need(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def trim(seq):
    out = list(seq)
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def add(*polys):
    c = [0] * max(map(len, polys), default=0)
    for p in polys:
        for i, x in enumerate(p):
            c[i] += x
    return trim(c)


def mul(*polys):
    out = [1]
    for p in polys:
        if not p or not out:
            return ()
        c = [0] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            if a:
                for j, b in enumerate(p):
                    if b:
                        c[i + j] += a * b
        out = c
    return trim(out)


def diff(a, b):
    return add(a, tuple(-x for x in b))


def scale(a, t):
    return trim(t * x for x in a)


def xpow(e):
    return (0,) * e + (1,)


def linear(a, b, n):
    return tuple(comb(n, j) * a ** (n - j) * b**j for j in range(n + 1))


# Certify positivity on [left/base,right/base] by positive coefficients
# after substituting (left+right*t)/(base*(1+t)) and clearing denominators.
# If the interval is too wide, split it without any floating arithmetic.
def certify(p, left, right, base, depth=0):
    need(p and right > left and base > 0, "input")
    n = len(p) - 1
    # Homogeneous Horner evaluation with two linear forms.
    c = [p[-1]]
    for k in range(1, n + 1):
        coeff = p[n - k] * base**k
        d = [0] * (k + 1)
        b = 1
        for i in range(k):
            d[i] += c[i] * left + coeff * b
            d[i + 1] += c[i] * right
            b = b * (k - i) // (i + 1)
        d[k] += coeff
        c = d
    need(c[0] > 0 and c[-1] > 0, "not strict", depth, left, right, base)
    if min(c) >= 0:
        return 1
    need(depth < 7, "unresolved", left, right, base)
    a = certify(p, 2 * left, left + right, 2 * base, depth + 1)
    b = certify(p, left + right, 2 * right, 2 * base, depth + 1)
    return a + b


def tables(q, m):
    # Dynamic recursion on remaining endpoint counts in nondecreasing
    # lexicographic order. Pad missing rows by 00 at the end.
    def extend(A, B, last):
        if A + B == 0:
            yield ()
            return
        for a in range(A + 1):
            for b in range(min(B, q - a) + 1):
                if a + b and (a, b) >= last:
                    for rest in extend(A - a, B - b, (a, b)):
                        yield ((a, b),) + rest

    for C in extend(m, m, (0, 0)):
        yield ((0, 0),) * (2 * m - len(C)) + C


@cache
def lower_M(q, a, b):
    if not a * b:
        return F(4 ** (a + b))
    if (a, b) == (1, 1):
        return F(4 * (q - 2) ** (q - 2), q**q)
    # Two rational test points near opposite reflections of sqrt(1-t/q).
    ns = 10000
    center = isqrt(ns * ns * (q - a - b) // q)

    def w(t):
        return t ** (2 * (q - a - b)) * (1 - t) ** (2 * a) * (1 + t) ** (2 * b)

    return max(w(F(center * s, ns)) for s in (-1, 1))


@cache
def row(q, a, b):
    # Factor the marginal sum by x^(2q+1).
    # Its x-atom uses y=xz and 1+x=x(2+z), and likewise for y.
    # Common power is x^(2q+1) per row and constants cancel across tables.
    first = mul(xpow(2 * a), linear(2, 1, 2 * b))
    second = mul(xpow(2 * q + 1 - 2 * (a + b)), linear(1, 2, 2 * b))
    return first, second


def sign_tests():
    checks = intervals = count = 0
    for q, max_m in ((3, 5), (4, 4), (6, 3), (9, 3), (15, 2)):
        d = lower_M(q, 1, 1)
        for m in range(1, max_m + 1):
            B = ((0, 0), (1, 1)) * m
            X, Y = zip(*(row(q, *z) for z in B))
            target = add(mul(*X), mul(*Y))
            paired = mul(*(add(x, y) for x, y in zip(X, Y, strict=True)))
            for C in tables(q, m):
                if C.count((1, 1)) == m:
                    continue
                ratio = prod(lower_M(q, *z) for z in C) / d**m
                need(ratio >= 4 ** (m - C.count((1, 1))), "row gain", q, m, C)
                X, Y = zip(*(row(q, *z) for z in C))
                need(add(mul(*X), mul(*Y)) == target, "target", q, m, C)
                other = mul(*(add(x, y) for x, y in zip(X, Y, strict=True)))
                r = m - C.count((1, 1))
                f = diff(scale(other, ratio.numerator), scale(paired, ratio.denominator * 4**r))
                intervals += certify(f, 3, 4 * q, 6 * q)
                count += 1
                for s in (-1, 1):
                    A = 2 * ratio.numerator
                    B5 = 5 * ratio.denominator
                    f = add(scale(other, A), scale(paired, -B5), scale(target, s * (A - B5)))
                    intervals += certify(f, 3, 4 * q, 6 * q)
                    checks += 1
    print(
        "Missing-pair inequalities",
        count,
        "and signed inequalities",
        checks,
        "on",
        intervals,
        "subintervals",
    )


def q2row(a, b):
    poly = mul(xpow(5 - 2 * (a + b)), linear(1, -1, 2 * a), linear(1, 1, 2 * b))
    if a + b == 2:
        return add(poly, (1, -1))
    return poly


def tangent_tests():
    checks = intervals = 0
    for m in range(1, 6):
        A0 = 16**m
        N0 = scale(mul(*((q2row(0, 0), q2row(1, 1)) * m)), A0)
        T = scale(mul(xpow(6 * m), linear(1, -1, 2 * m), linear(1, 1, 2 * m)), A0)
        P = xpow(2 * m)
        v0 = diff(scale(N0, A0), mul(T, T))
        z0 = diff(N0, mul(P, T))
        u = diff((1,), mul(P, P))
        determinant = diff(mul(u, v0), mul(z0, z0))
        intervals += certify(v0, 7, 9, 10) + certify(determinant, 7, 9, 10)
        checks += 2
        for C in tables(2, m):
            r = m - C.count((1, 1))
            if r == 0:
                continue
            N = scale(mul(*(q2row(*z) for z in C)), A0)
            gain = diff(scale(N, 16 ** (m + r)), scale(N0, A0))
            dz = diff(N, N0)
            f = diff(mul(determinant, gain), mul(v0, dz, dz))
            intervals += certify(f, 7, 9, 10)
            checks += 1
    print(
        "Strict variance and tangent inequalities", checks, "certified subintervals", intervals
    )


if __name__ == "__main__":
    sign_tests()
    tangent_tests()
