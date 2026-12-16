#!/usr/bin/env python3
"""Exact finite tests for Local polynomial interpolation between Wilson measures.

The U(1) test checks the adjoint insertion against the actual two-link Wilson
action at identity exterior, order by order in a formal coupling variable.
It also uses quaternion arithmetic for the SU(2) mixed derivative identity.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

ORDER = 7


def term(i, j, degree=0, coeff=1):
    return {(i, j, degree): F(coeff)}


def add(*terms):
    total = {}
    for p in terms:
        for key, value in p.items():
            total[key] = total.get(key, 0) + value
    return {k: v for k, v in total.items() if v}


def scale(p, c):
    return {k: c * v for k, v in p.items()}


def multiply(p, q):
    result = {}
    for (x, y, t), a in p.items():
        for (u, v, s), b in q.items():
            if t + s > ORDER:
                continue
            key = x + u, y + v, t + s
            result[key] = result.get(key, 0) + a * b
    return {k: v for k, v in result.items() if v}


def deriv(p, axis):
    # Euler derivatives (1/i) d/dx have formal bilinear adjoint -Euler.
    return {k: k[axis] * v for k, v in p.items() if k[axis]}


def cosine(x, y):
    return scale(add(term(x, y), term(-x, -y)), F(1, 2))


def check_abelian():
    # Five other plaquettes per link and one common plaquette.
    one = term(0, 0)
    t = term(0, 0, 1)
    action = add(scale(one, 11), scale(cosine(1, 0), -5),
                 scale(cosine(0, 1), -5), scale(cosine(1, 1), -1))
    mixed = deriv(deriv(action, 1), 0)
    third = deriv(mixed, 0)
    assert add(multiply(mixed, mixed), scale(multiply(third, third), -1)) == one
    grad = [multiply(t, deriv(action, i)) for i in range(2)]

    def adjoint(p, axis, c):
        return add(scale(deriv(p, axis), -1), scale(multiply(grad[axis], p), c))

    def substitute(f):
        # The numerator of P* F, with beta=t and lambda=2t.
        a = adjoint(multiply(mixed, f), 0, 2)
        b = adjoint(adjoint(multiply(third, f), 0, 2), 0, 2)
        return adjoint(add(a, scale(b, -1)), 1, 1)

    def density(c):
        series = step = one
        exponent = scale(multiply(t, action), -c)
        for j in range(1, ORDER + 1):
            step = scale(multiply(step, exponent), F(1, j))
            series = add(series, step)
        return series

    def integrals(p, w):
        return [sum(a * w.get((-i, -j, degree - k), 0)
                    for (i, j, k), a in p.items())
                for degree in range(ORDER + 1)]

    low, high = density(1), density(2)
    tests = 0
    for i, j in product(range(-3, 4), repeat=2):
        f = term(i, j)
        value = substitute(f)
        assert integrals(value, low) == [0] * (ORDER + 1)
        assert integrals(value, high) == integrals(scale(multiply(t, f), -1), high)
        tests += 2 * (ORDER + 1)
    return tests


def quaternion(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e - b*f - c*g - d*h, a*f + b*e + c*h - d*g,
            a*g - b*h + c*e + d*f, a*h + b*g - c*f + d*e)


def check_su2():
    # The four generator products are -1, i, j, k.
    axes = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    words = [quaternion(axes[i], axes[j])
             for i, j in ((0, 0), (1, 2), (2, 0), (0, 1))]
    count = 0
    for t in product(range(-2, 3), repeat=3):
        r = sum(x*x for x in t)
        g = (F(1 - r, 1 + r),) + tuple(F(2*x, 1 + r) for x in t)
        assert sum(quaternion(w, g)[0] ** 2 for w in words) == 1
        count += 1
    return count


def check_balanced_cost():
    tests = 0
    for m in range(1, 10):
        for p, q in product((F(1, 5), F(1, 3), F(1, 2), F(4, 5)), repeat=2):
            if p == q:
                continue
            def law(r):
                return [comb(m, k) * r**k * (1 - r)**(m - k) for k in range(m+1)]

            values = list(zip(law(p), law(q)))
            breaks = {y / (x + y) for x, y in values}
            b = min(sum(abs(t*x - (1-t)*y) for x, y in values) for t in breaks)
            variation = sum(abs(x - y) for x, y in values) / 2
            assert 0 < variation / 2 <= b <= variation
            assert 1 - b <= 2 * (1 - variation)
            tests += 1
    return tests


if __name__ == "__main__":
    print("U(1) conditional Laurent coefficients", check_abelian())
    print("SU(2) mixed derivative identities", check_su2())
    print("Balanced binary product comparisons", check_balanced_cost())
