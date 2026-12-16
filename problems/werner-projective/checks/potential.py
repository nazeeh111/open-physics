#!/usr/bin/env python3
"""A second check of the comparison with the published dyadic cap.
Use quotient Legendre recurrences and direct evaluation on a fine mesh.
"""

import json
from fractions import Fraction as F
from math import isqrt, lcm
from pathlib import Path
from hashlib import sha256

BASE = Path(__file__).resolve().parent
S = 1 << 156
SMALL = F(1, 10**26)
GRID = 4096


def validate(v):
    if not v:
        raise ArithmeticError("failed second angular comparison")


def recurrence(n, a, b, limit):
    # Coefficients of ((2n-1)t b - (n-1)a)/n. For the Gauss moments
    # multiplication by t is in R[t]/(P_70), with P_70 set to zero.
    step = []
    for j in range(limit):
        w = 2 * j + 3
        d = 2 * j - 1
        left = j * b[j - 1] if j and j <= len(b) else 0
        right = (j + 1) * b[j + 1] if j + 1 < len(b) else 0
        v = a[j] if j < len(a) else 0
        step.append(
            ((2 * n - 1) * (left * w + right * d) - (n - 1) * v * d * w) // (n * d * w)
        )
    return step


def gauss(L):
    a, b = [], [S]
    q = [S]
    for n in range(1, L + 1):
        a, b = b, recurrence(n, a, b, 70)
        q.append(b[0])
    # Every evaluation at a quadrature node has error < 70 n(n+1)/(2 S).
    validate(all(abs(v) <= 70 * 140**2 for v in q[1:140]))
    return q


def scalar_grid(t, end, value=S):
    a, b = 0, value
    yield b
    for i in range(1, end + 1):
        a, b = b, ((2 * i - 1) * t * b - (i - 1) * S * a) // (i * S)
        yield b


def density(numbers):
    m = 2 * (len(numbers) - 1)
    z = [0] * (m + 1)
    z[::2] = numbers
    B = max(map(abs, z))
    validate(0 < B < 2**90)
    a, b = [], [S * (2 * i + 1) * c for i, c in enumerate(z)]
    d = sum(x * y for x, y in zip(z, b))
    r = [S]
    for n in range(1, 2 * m + 1):
        a, b = b, recurrence(n, a, b, min(m + n + 1, 3 * m - n + 1))
        r.append(sum(x * y for x, y in zip(z, b)) * S // d if n % 2 == 0 else 0)
    # Scale S on the original coefficients. Each step adds less than
    # (m+n+1)/S pointwise, so each normalized moment has error < 2^-120.
    # The truncated rows agree with the full recurrence on the needed cone.
    x = F(996494, 10**6)
    ps = list(scalar_grid(x * S // 1, 2 * m + 1))
    v = sum(r[j] * (ps[j + 1] - ps[j - 1]) for j in range(2, 2 * m + 1, 2))
    return r + [0, 0], x + F(v, S * S) + SMALL


def polynomials(a, q):
    # cos(theta) in the paper is the dot product z between the field
    # axis and x. Use a direct recurrence for the two coefficient lists.
    t = (S + 2 * a[2]) // 3
    L = len(a) - 1
    P = [0] * (L + 1)
    J = [0] * (L + 1)
    for j in range(140, L, 2):
        P[j] = (2 * j + 1) * a[j] * q[j] // (S * j * (j + 1))
    for j in range(139, L, 2):
        left = j * a[j - 1] * q[j - 1]
        right = (j + 1) * a[j + 1] * q[j + 1]
        # Rearranged difference from the tilt of the degree-one term.
        top = j * (j + 1) * S * (a[j - 1] - a[j + 1]) * (q[j + 1] - q[j - 1]) + (
            2 * j + 1
        ) * (S - t) * (left + right)
        v = top // ((2 * j + 1) ** 2 * S * S)
        J[j + 1] += v
        J[j - 1] -= v
    return P, J, t


def cosine():
    # Machin's formula and direct Taylor series. Only first quadrant needed.
    def arctan(q):
        return sum(
            (-1) ** k * (S // ((2 * k + 1) * q ** (2 * k + 1))) for k in range(100)
        )

    pi = 16 * arctan(5) - 4 * arctan(239)
    validate(5**201 > S)
    tab = []
    for i in range(GRID + 1):
        t = pi * i // (2 * GRID)
        z = S
        for k in range(60, 0, -1):
            z = S - t * t * z // (S * S * (2 * k - 1) * (2 * k))
        tab.append(max(0, min(S, z)))
    return tab


def examine(p, c):
    # Evaluate the Legendre polynomial and its second derivative at cos theta.
    # In theta coordinates, (d^2/dtheta^2) P_j(cos theta) =
    # z P'_j(z) - j(j+1) P_j(z).
    N = len(p) - 1
    deriv = [0] * (N + 1)
    v = 0
    for i in range(N - 1, 0, -2):
        v += p[i + 1]
        deriv[i] = (2 * i + 1) * v
    d = [-i * (i + 1) * a for i, a in enumerate(p)]
    for i in range(1, N, 2):
        d[i - 1] += i * deriv[i] // (2 * i + 1)
        d[i + 1] += (i + 1) * deriv[i] // (2 * i + 1)
    validate(sum(map(abs, p)) < S and sum(map(abs, d)) < (2**24) * S)
    fourth = F(sum(abs(x) * i**4 for i, x in enumerate(p)), S)
    # theta grid spacing pi/(2M). 309/1000 > pi^2/32
    g = F(309, 1000 * GRID**2)
    a = [
        (sum(x * y for x, y in zip(p, vals)), abs(sum(x * y for x, y in zip(d, vals))))
        for vals in c
    ]
    out = []
    for (x, r), (y, s) in zip(a, a[1:]):
        err = g * (F(max(r, s), S * S) + g * fourth) + SMALL
        out.append((F(max(x, y), S * S) + err, F(max(abs(x), abs(y)), S * S) + err))
    return out


def ceilroot(x):
    validate(x >= 0)
    return F(1 + isqrt(x * 10**56 // 1), 10**28)


def check(data):
    b = data["coefficients"]
    validate(len(b) == 257 and all(type(x) == int for x in b))
    a, tail = density(b)
    q = gauss(len(a) - 1)
    P, J, t = polynomials(a, q)
    print("Distribution and both polynomials checked", len(P), flush=True)
    grid = cosine()
    vals = [list(scalar_grid(x, len(P) - 1)) for x in grid]
    print("Legendre table built", len(vals), flush=True)
    env = examine(P, vals)
    hi = max(y for x, y in examine(J, vals))
    norm2 = F(sum((x * x // (2 * i + 1) + 1) for i, x in enumerate(P)), S * S)
    r2 = slope = F(0)
    r = 0
    for i in reversed(range(GRID)):
        r = max(r, -(-env[i][0] * 10**18 // 1))
        r2 += F((grid[i] - grid[i + 1] + 5000) * r * r, S * 10**36)
        if i < GRID - 1:
            slope += F((grid[GRID - i - 1] - grid[GRID - i] + 5000) * r, S * 10**18)
        else:
            slope -= F((grid[1] - 2500) * r, S * 10**18)
    # Telescoping the lengths of the cap boundaries gives a negative
    # terminal term for the last band next to the equator.
    print(
        "Alternative estimates scaled up by 10^15",
        [-(-k * 10**15 // 1) for k in [tail, ceilroot(norm2), ceilroot(r2), slope, hi]],
        flush=True,
    )
    m = F(898, 1000)
    k = (1 - m) / F("0.9994182859735758") ** 2
    y = m + k * (F(t, S) - SMALL)
    validate(slope >= 0 and y >= 1 and tail >= 0)
    validate(1 - F(t, S) + SMALL < F("0.000665511417") and tail < F("0.00000006969"))
    validate(
        ceilroot(norm2) + SMALL < F("0.00000003161")
        and ceilroot(r2) < F("0.00000003003")
    )
    validate(slope < F("0.00000006742") and hi < F("0.00000105109"))
    upper = (
        F("0.69235000000601")
        + tail / 4
        + 12 * (ceilroot(norm2) + ceilroot(r2) + SMALL)
        + 10 * slope
        + F(63, 2) * k * hi
    ) / y
    print("Visibility upper scaled by 10^15", -(-upper * 10**15 // 1), flush=True)
    return upper


if __name__ == "__main__":
    raw = (BASE / "axes.json").read_bytes()
    print("axes.json", sha256(raw).hexdigest(), flush=True)
    validate(check(json.loads(raw)) < F("0.692319635"))
