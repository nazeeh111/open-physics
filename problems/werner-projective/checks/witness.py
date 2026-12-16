#!/usr/bin/env python3
"""Return entrywise integer enclosures for either nearby finite Bell example."""

import argparse
import json
from functools import lru_cache
from math import isqrt, lcm
from fractions import Fraction as F
from pathlib import Path
from axes import C, RHO, ROOT70, need

Q = 1 << 270
ONE = (Q, Q)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def times(x, y):
    z = [a * b for a in x for b in y]
    return min(z) // Q, -(-max(z) // Q)


def scale(x, a, b=1):
    need(b > 0)
    p, q = sorted((a * x[0], a * x[1]))
    return p // b, -(-q // b)


def exact(x):
    return scale(ONE, x.numerator, x.denominator)


def sqrt(v):
    need(v[0] >= 0)
    return isqrt(v[0] * Q), isqrt(v[1] * Q) + 1


def atan(n):
    x = sum((-1) ** k * (Q // ((2 * k + 1) * n ** (2 * k + 1))) for k in range(100))
    need(n**201 > Q)
    return x - 101, x + 101


PI = add(scale(atan(5), 16), scale(atan(239), -4))


def direction(j, n):
    # Taylor series of sin and cos at an angle in [-pi,pi].
    x = scale(PI, j if j <= n else j - 2 * n, n)
    a = neg(times(x, x))

    def series(shift):
        term = ONE
        for k in range(75, 0, -1):
            r = 2 * k + shift
            term = add(ONE, scale(times(a, term), 1, r * (r - 1)))
        return times(x, term) if shift else term

    from math import factorial

    need(factorial(151) > 4**151 * Q)
    return add(series(0), (-1, 1)), add(series(1), (-1, 1))


def sturm(n, x):
    # Count the roots above x/Q using the variations from P_0 to P_n.
    # For a fixed x, the error of the Legendre recurrence in units
    # of Q is at most i(i+1)/2. An exact integer fallback covers ties.
    a, b = Q, x
    count = 0
    need(0 < x < Q)
    for j in range(2, n + 1):
        a, b = b, ((2 * j - 1) * x * b - (j - 1) * Q * a) // (j * Q)
        if abs(b) <= j * (j + 1) // 2:
            return full(n, x)
        count += int((a < 0) != (b < 0))
    return count, a, b


def full(n, x):
    a, b = 1, x
    count = 0
    s = 1
    d = Q
    for j in range(2, n + 1):
        a, b = b, (2 * j - 1) * x * b - (j - 1) ** 2 * Q**2 * a
        if b:
            count += int((b > 0) != (s > 0))
            s = b
        d *= j * Q
    return count, a * Q // (d // (n * Q)), b * Q // d


@lru_cache(None)
def height(n, k):
    need(n % 2 == 0 and 0 <= k < n // 2)
    left, right = 0, Q
    for _ in range(166):
        c = (left + right) // 2
        if sturm(n, c)[0] >= n // 2 - k:
            left = c
        else:
            right = c
    a, p, v = sturm(n, left)
    b, _, w = sturm(n, right)
    need(a == n // 2 - k and a - b == 1)
    need(v * w < 0 and min(abs(v), abs(w)) > n * n)
    err = n * n * (right - left + 1)
    lo = abs(p) - err
    hi = abs(p) + err
    need(lo > 0)
    z = (left, right)
    r = add(ONE, neg(times(z, z)))
    # The ordinary Gauss weight is divided by the number of longitudes.
    lower = Q * Q * r[0] // (n**3 * hi**2)
    upper = -(-Q * Q * r[1] // (n**3 * lo**2))
    return z, sqrt(r), (lower, upper)


def node(n, i):
    k, j = divmod(i, 2 * n)
    z, r, w = height(n, k)
    c, s = direction(j, n)
    return [times(c, r), times(s, r), z], w


def axis_moment(b):
    # ||t B||^2 / ||B||^2 for the polynomial giving the axis density.
    den = sum((4 * j + 1) * v * v for j, v in enumerate(b))
    top = sum(
        F(((2 * j + 1) * v + (2 * j + 2) * w) ** 2, 4 * j + 3)
        for j, (v, w) in enumerate(zip(b, b[1:] + [0]))
    )
    return top / den


@lru_cache(None)
def filters(n):
    # Exact multipliers of T_n, computed by multiplying its square root by P_l.
    norm = lcm(*range(1, 2 * (n + 22) + 2))
    a = [0] * (n - 1)
    b = [norm * (2 * j + 1) * (n - j) for j in range(n)]
    total = sum(v * (n - i) for i, v in enumerate(b))
    out = []
    for l in range(1, 22):
        row = []
        a = a + [0, 0]
        for j in range(len(b) + 1):
            x, y = 2 * j - 1, 2 * j + 3
            u = b[j - 1] if j else 0
            v = b[j + 1] if j + 1 < len(b) else 0
            p, r = divmod(
                (2 * l - 1) * (u * j * y + v * (j + 1) * x) - (l - 1) * a[j] * x * y,
                l * x * y,
            )
            need(r == 0)
            row.append(p)
        a, b = b, row
        if l % 2:
            out.append(F(sum(b[i] * (n - i) for i in range(n)), total))
    need(out[0] == 1 - F(3, n * n + n + 1))
    return out


def dot(x, y):
    v = (0, 0)
    for a, b in zip(x, y, strict=True):
        v = add(v, times(a, b))
    return v


def compute(n, i, j, mu):
    need(n in (12, 340, 680) and 0 <= i < n * n and 0 <= j < n * n)
    beta = RHO + (1 - RHO) * mu / ROOT70**2
    lambdas = [F(1)] + [x / beta for x in C]
    x, wi = node(n, i)
    y, wj = node(n, j)
    for vec in (x, y):
        u, v = dot(vec, vec)
        need(u <= Q <= v and v - u < Q // 10**30)
    t = dot(x, y)
    p = [ONE, t]
    for l in range(2, 22):
        p.append(
            scale(add(scale(times(t, p[-1]), 2 * l - 1), scale(p[-2], 1 - l)), 1, l)
        )
    r = (0, 0)
    for l, c, d in zip(range(1, 22, 2), lambdas, filters(n), strict=True):
        r = add(r, times(p[l], exact((2 * l + 1) * c * d * d)))
    z = times(r, times(wi, wj))
    need(z[1] - z[0] < Q // 10**30)
    return x, y, z


def show(label, values):
    print(label, [[a * 10**30 // Q, -(-b * 10**30 // Q)] for a, b in values])


def run():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("i", nargs="?", type=int)
    ap.add_argument("j", nargs="?", type=int)
    ap.add_argument("--order", type=int, choices=[340, 680], default=680)
    ap.add_argument("--test", action="store_true")
    args = ap.parse_args()
    n = args.order
    first, second = (264, 61940) if n == 340 else (12345, 403210)
    i = first if args.i is None else args.i
    j = second if args.j is None else args.j
    if not (0 <= i < n * n and 0 <= j < n * n):
        ap.error(f"indices at order {n} must be between 0 and {n*n-1}")
    positions = i, j
    b = json.loads((Path(__file__).resolve().parent / "axes.json").read_bytes())[
        "coefficients"
    ]
    mu = axis_moment(b)
    if args.test:
        for k in range(12):
            s = (0, 0)
            for a in range(6):
                z, _, w = height(12, a)
                t = w
                for _ in range(2 * k):
                    t = times(t, z)
                s = add(s, scale(t, 24))
            need((2 * k + 1) * s[0] <= Q <= (2 * k + 1) * s[1])
        for n in (340, 680):
            j = n * n - 1
            x, y, t = compute(n, 0, j, mu)
            u, v, w = compute(n, j, 0, mu)
            need((x, y, t) == (v, u, w))
            need(compute(n, j, j, mu)[2][0] > 0)
        print("Gauss moments, filter multipliers, extreme heights and symmetry passed.")
    n = args.order
    x, y, t = compute(n, *positions, mu)
    print("Order", n, "settings per side", n * n, "interval units 10^-30")
    print("Indices", *positions)
    show("Alice", x)
    show("Bob", y)
    show("matrix entry", [t])
    q = filters(n)[0] ** 2
    print("Coordinate score", q)
    if n == 680:
        need(F("0.692329") * q > F("0.692319635"))
    print(
        "The sign bound for this matrix uses the angular and published cap estimates."
    )


if __name__ == "__main__":
    run()
