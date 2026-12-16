#!/usr/bin/env python3
"""Integer checks for the comparison from the two cited dyadic estimates."""

from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import comb, isqrt, lcm
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
C = [
    F(a, 10**15)
    for a in (
        -677120330488512,
        483849243727984,
        -249662042304690,
        85138888812188,
        -7551814167267,
        -9832431134753,
        4823648804361,
        -1709154049270,
        2285278736,
        -1344034909000,
    )
]
CAP = F("0.692350000006")
H = F("0.996494")
RHO = F("0.898")
ROOT70 = F("0.9994182859735758")
R = 10**44
PAD = F(1, 10**32)


def need(v, message="failed comparison"):
    if not v:
        raise ArithmeticError(message)


def div(a, b):
    t, rem = divmod(a, b)
    need(rem == 0, "nonzero remainder")
    return t


def sqrt_up(v):
    need(v >= 0)
    return F(isqrt(v * 10**64 // 1) + 1, 10**32)


def root_test():
    width = F(2, 10**16)
    for s in [-1, 1]:
        x = ROOT70 + s * width
        u, v = F(1), x
        for n in range(2, 71):
            need(v > 0)
            u, v = v, ((2 * n - 1) * x * v - (n - 1) * u) / n
        need(s * v > 0)
        need(abs((1 - RHO) * (1 / ROOT70**2 - 1 / x**2)) < F(1, 10**14))


@lru_cache(None)
def powers(n):
    # Ascending even monomials of 2^n P_n.
    need(n % 2 == 0)
    x = comb(2 * n, n)
    r = [x]
    for j in range(n // 2):
        r.append(
            div(
                -r[-1] * (n - 2 * j) * (n - 2 * j - 1),
                2 * (j + 1) * (2 * n - 2 * j - 1),
            )
        )
    need(sum(r) == 2**n)
    return r[::-1]


def angular(b):
    k = 2 * (len(b) - 1)
    f = [0] * len(b)
    for j, x in enumerate(b):
        m = (4 * j + 1) * x * 2 ** (k - 2 * j)
        for i, y in enumerate(powers(2 * j)):
            f[i] += m * y
    square = [0] * (k + 1)
    for i, a in enumerate(f):
        for j, y in enumerate(f):
            square[i + j] += a * y
    # Common scale for all integrals of t^(2i) against this square.
    D = lcm(*range(1, 4 * k + 2, 2))
    ints = [D // (2 * j + 1) for j in range(2 * k + 1)]
    M = [sum(a * ints[j + i] for i, a in enumerate(square)) for j in range(k + 1)]
    need(
        M[0] > 0
        and M[0] == D * 4**k * sum((4 * i + 1) * x * x for i, x in enumerate(b))
    )
    a = [F(0)] * (2 * k + 3)
    for i in range(k + 1):
        a[2 * i] = F(sum(x * y for x, y in zip(powers(2 * i), M)), 2 ** (2 * i) * M[0])
    mu = F(M[1], M[0])
    need(a[0] == 1 and 3 * mu == 1 + 2 * a[2] and max(map(abs, a)) == 1)
    v = 0
    for i in range(k, -1, -1):
        v = v * H**2 + square[i] * ints[i]
    return a, mu, v * H / M[0]


def gauss(L):
    # At the Gauss points P_70 vanishes. Its leading coefficient
    # gives a common denominator for all higher monomial moments.
    c = powers(70)
    D = lcm(*range(1, 70, 2)) * c[-1] ** (L // 2 - 34)
    M = [D // (2 * j + 1) for j in range(35)]
    while len(M) <= L // 2:
        M.append(div(-sum(x * y for x, y in zip(c[:-1], M[-35:])), c[-1]))
    q = [F(0)] * (L + 1)
    for n in range(0, L + 1, 2):
        x = sum(u * v for u, v in zip(powers(n), M))
        if 0 < n < 140:
            need(x == 0)
        q[n] = F(x * R // (D << n), R)
    need(q[0] == 1 and max(map(abs, q)) == 1)
    return q


def make(a, q, mu):
    L = len(a) - 3
    phi = [0] * (L + 3)
    psi = [0] * (L + 3)
    for j in range(140, L + 1, 2):
        phi[j] = (2 * j + 1) * a[j] * q[j] * R // (j * (j + 1))
    for j in range(139, L + 2, 2):
        avg = (
            ((j + 1) * a[j + 1] + j * a[j - 1])
            * ((j + 1) * q[j + 1] + j * q[j - 1])
            / (2 * j + 1)
        )
        h = avg - mu * ((j + 1) * a[j + 1] * q[j + 1] + j * a[j - 1] * q[j - 1])
        e = h * R // (2 * j + 1)
        psi[j + 1] += e
        psi[j - 1] -= e
    return phi, psi


def cos_series(p):
    n = len(p) - 1
    c = [comb(2 * i, i) for i in range(n + 1)]
    out = [0] * (n // 2 + 1)
    for i in range(0, n + 1, 2):
        x = p[i] * 4 ** (n - i)
        for j in range(i // 2 + 1):
            out[j] += x * c[i // 2 - j] * c[i // 2 + j] * (1 + (j > 0))
    need(sum(out) == sum(p) * 4**n)
    return [v // 4**n for v in out]


def trig(M):
    # cos(j pi/M), within 2/R by half angles at scale R^2.
    S = R**2
    x = [S, 0]
    while len(x) < M // 2 + 1:
        y = x + [-v for v in x[-2::-1]]
        x = [
            v for i, c in enumerate(y[1::2]) for v in (x[i], isqrt((S + c) * S // 2))
        ] + [0]
    need(len(x) == M // 2 + 1)
    return [
        v // R for v in x + [-v for v in x[-2::-1]] + [-v for v in x[1:]] + x[-2:0:-1]
    ]


def series_grid(p, M, table):
    # Both trigonometric polynomials, with frequencies 2i.
    c = cos_series(p)
    need(sum(map(abs, c)) < R)
    n = [(i, a, i * i * a) for i, a in enumerate(c) if a]
    fourth = sum(abs(a) * i**4 for i, a, _ in n)
    pad = F(5, 4 * M * M)
    adj = pad * F(fourth, R)
    grid = []
    for j in range(M + 1):
        x = y = 0
        for i, a, b in n:
            v = table[(i * j) % (2 * M)]
            x += a * v
            y += b * v
        grid.append((x, abs(y)))
    for (x, y), (v, w) in zip(grid, grid[1:]):
        error = pad * (F(max(w, y), R**2) + adj) + PAD
        yield F(max(x, v), R**2) + error, F(max(abs(x), abs(v)), R**2) + error


def estimates(phi, psi, M=4096):
    cos = trig(2 * M)
    need(len(cos) == 4 * M)
    tab = cos[::2]
    vals = [max(0, -(-x * 10**19 // 1)) for x, y in series_grid(phi, M, tab)]
    cap = max(y for x, y in series_grid(psi, M, tab))
    for k in reversed(range(M - 1)):
        vals[k] = max(vals[k], vals[k + 1])
    norm = sum(x * x * (cos[k] - cos[k + 1] + 4) for k, x in enumerate(vals))
    rim = sum((vals[k - 1] - vals[k]) * (cos[M - k] + 2) for k in range(1, M))
    norm_r = sqrt_up(F(norm, R * 10**38))
    norm_phi = (
        sqrt_up(sum(F(x * x, R * R * (2 * j + 1)) for j, x in enumerate(phi))) + PAD
    )
    return norm_phi, norm_r, F(rim, R * 10**19), cap


def constants(mu):
    kappa = (1 - RHO) / ROOT70**2
    beta = RHO + kappa * mu
    y = [beta] + C
    gap = max(abs(z / y[0] - F("0.999937") * x) for x, z in zip(C, y[1:]))
    a = F("0.584") ** 2
    need(max(map(abs, C)) <= F("0.678") and RHO + kappa < F("1.001"))
    need((3 * F("1.001") ** 2 + F("0.678") ** 2) / 4 < F("0.94") ** 2)
    need(F("0.691273") + gap < F("0.692"))
    need(0 < 2 * y[0] < F("2.01"))
    need(max(abs(v) * i * (i + 1) for i, v in zip(range(3, 22, 2), y[1:])) < F("14.52"))
    need(a * F("2.01") ** 2 + (1 - a) * F("14.52") ** 2 < 144)
    b = sum((2 * j + 1) * j * (j + 1) * v * v / 2 for j, v in zip(range(1, 22, 2), y))
    need(b < 100)
    return y[0], kappa


def show(name, x):
    print(name, -(-x * 10**16 // 1), flush=True)


def check(data):
    b = data["coefficients"]
    need(len(b) == 257 and all(type(x) is int for x in b))
    root_test()
    a, mu, outside = angular(b)
    need(0 <= outside < 1 and 0 < mu < 1)
    print(
        "Angular polynomial degree",
        len(a) - 3,
        "upper values scaled by 10^16",
        flush=True,
    )
    show("outside", outside)
    show("second moment deficit", 1 - mu)
    q = gauss(len(a) - 1)
    phi, psi = make(a, q, mu)
    p, r, t, high = estimates(phi, psi)
    show("potential norm", p)
    show("envelope norm", r)
    show("boundary sum", t)
    show("primitive norm", high)
    y, kappa = constants(mu)
    show("one minus first multiplier", 1 - y)
    need(1 - mu <= F("0.000665511417") and outside <= F("0.00000006969"))
    need(p <= F("0.00000003161") and r <= F("0.00000003003"))
    need(t <= F("0.00000006742") and high <= F("0.00000105109"))
    need(kappa < F("0.102119") and y > F("1.000050812"))
    shown = (
        CAP
        + F(1, 10**14)
        + F("0.00000006969") / 4
        + 12 * F("0.00000006164")
        + 10 * F("0.00000006742")
        + F(63, 2) * F("0.102119") * F("0.00000105109")
    ) / F("1.000050812")
    need(shown < F("0.692319635"))
    bound = (
        CAP
        + F(1, 10**14)
        + outside / 4
        + 12 * (p + r)
        + 10 * t
        + F(3, 2) * kappa * 21 * high
    ) / y
    show("critical visibility", bound)
    print("Reciprocal, floored", 10**16 // bound, flush=True)
    return bound


if __name__ == "__main__":
    raw = (ROOT / "axes.json").read_bytes()
    print("axes.json", sha256(raw).hexdigest(), flush=True)
    cap = check(json.loads(raw))
    limit = F("0.692319635")
    need(cap < limit)
    for n, ratio in [(340, "1.444344"), (680, "1.4444"), (20000000, "1.444419527405")]:
        value = (1 - F(3, n * n + n + 1)) ** 2
        need(value > F(ratio) * limit)
        if n == 680:
            need(
                value == F(214441234084, 214444012561) and F("0.692329") * value > limit
            )
        print("Order", n, "finite ratio above", ratio, flush=True)
