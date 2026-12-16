#!/usr/bin/env python3
"""Independent interval law check using beta integrals and Rodrigues' formula."""

from fractions import Fraction as F
from hashlib import sha256
from math import lcm, comb, isqrt, factorial, prod
from pathlib import Path
import json, os, tempfile
import orders, square
from degree9 import need

ROOT = Path(__file__).resolve().parent


def normalized(a, b, i, L):
    # J_j = integral of t^j times t*x^A*(1-x)^B on the interval.
    # Return J_j/(3 J_1) for the required odd j.
    A = i + (4 if a else 0)
    B = 8 - i + (4 if b < 1 else 0)
    if a:
        z = [F(0), F(1)]
        d = b * (A + 1) + a * (B + 1)
        for n in range(2 * L):
            z.append(((d + n * (a + b)) * z[-1] - a * b * n * z[-2]) / (n + A + B + 2))
        return [v / (3 * z[3]) for v in z[3::2]]
    r = [F(1, 3)]
    for j in range(1, 2 * L - 1, 2):
        r.append(r[-1] * b * b * (j + 2 * A + 2) / (j + 2 * A + 2 * B + 4))
    return r


def raw(a, b, i):
    # Expand the same function by binomial powers instead of multiplication.
    j = i + 4 * int(a > 0)
    k = 8 - i + 4 * int(b < 1)
    if a:
        q = [F(0)] * (j + k + 2)
        for s in range(j + 1):
            for t in range(k + 1):
                q[1 + s + t] += (
                    comb(j, s) * (-a) ** (j - s) * comb(k, t) * (-1) ** t * b ** (k - t)
                )
    else:
        q = [F(0)] * (2 * j + 2 * k + 2)
        for t in range(k + 1):
            q[1 + 2 * (j + t)] = F(comb(k, t) * (-1) ** t) / b ** (2 * (j + t))
    w = 3 * sum(c * (b ** (r + 2) - a ** (r + 2)) / (r + 2) for r, c in enumerate(q))
    need(w > 0)
    return [x / w for x in q]


def project(a, b, prices, count):
    need(
        len(prices) == 9
        and all(type(c) == int and c >= 0 for c in prices)
        and sum(prices) > 0
    )
    rr = [F(0)] * count
    pol = None
    for i, c in enumerate(prices):
        if not c:
            continue
        p = F(c, 10**16)
        rr = [x + p * y for x, y in zip(rr, normalized(a, b, i, count), strict=True)]
        row = raw(a, b, i)
        if pol is None:
            pol = [F(0)] * len(row)
        pol = [x + p * y for x, y in zip(pol, row, strict=True)]
    D = lcm(*(x.denominator for x in rr))
    u = [x.numerator * (D // x.denominator) for x in rr]
    X = []
    for j in range(count):
        n = 2 * j + 1
        fac = comb(2 * n, n)
        t = fac * u[j]
        for i in range(j):
            num = -(n - 2 * i) * (n - 2 * i - 1) * fac
            fac, r = divmod(num, 2 * (i + 1) * (2 * n - 2 * i - 1))
            need(not r)
            t += fac * u[j - i - 1]
        X.append(F(t * (2 * n + 1), D << n))
    need(X[0] == F(sum(prices), 10**16))
    # One integration by parts variant. Compute ||((1-t^2)F')'||_2^2
    # from the monomial expansion and use the exact residual in Bessel.
    v = [-n * (n + 1) * h for n, h in enumerate(pol)]
    for j in range(2, len(pol)):
        v[j - 2] += j * (j - 1) * pol[j]
    total = sum(
        c * d * (b ** (i + j + 1) - a ** (i + j + 1)) / (i + j + 1)
        for i, c in enumerate(v)
        for j, d in enumerate(v)
    )
    high = total - sum(
        (x * (2 * i + 1) * (2 * i + 2)) ** 2 / (4 * i + 3) for i, x in enumerate(X)
    )
    need(high >= 0)
    tail = F(isqrt(high * 10**54 // 1) + 1, 10**27 * 2 * count)
    return X, tail


def bump(a, b, prices):
    # Independently convert J(t)/t to powers in the unit variable, then
    # to Bernstein coefficients on each of the sixteen subintervals.
    n = 8 + 4 * (a > 0) + 4 * (b < 1)
    coeff = [F(0)] * (n + 1)
    for i, price in enumerate(prices):
        j = i + 4 * (a > 0)
        k = n - j
        if a:
            length = b - a
            norm = (
                3
                * length
                / ((n + 1) * comb(n, j))
                * (
                    a**2
                    + 2 * a * length * (j + 1) / (n + 2)
                    + length**2 * (j + 1) * (j + 2) / ((n + 2) * (n + 3))
                )
            )
        else:
            norm = (
                3
                * b**3
                * factorial(k)
                / (2 * prod(j + F(3, 2) + t for t in range(k + 1)))
            )
        for r in range(k + 1):
            coeff[j + r] += price * comb(k, r) * (-1) ** r / (10**16 * norm)
    d = lcm(*(q.denominator for q in coeff))
    raw = [int(q * d) * 16 ** (n - i) for i, q in enumerate(coeff)]
    L = lcm(*(comb(n, j) for j in range(n + 1)))
    best = 0
    for i in range(16):
        rows = [
            (L // comb(n, j))
            * sum(raw[r] * comb(r, j) * i ** (r - j) for r in range(j, n + 1))
            for j in range(n + 1)
        ]
        for p in range(n + 1):
            best = max(best, sum(rows[j] * comb(p, j) for j in range(p + 1)))
    return F(best, d * L * 16**n)


FLOORS = {(0, 40): 643, (65, 86): 2220, (70, 89): 995, (86, 97): 2030, (97, 100): 384}


def verify(exe, d):
    a, b = map(F, d["range"])
    need(0 <= a < b <= 1)
    K = d["K"]
    L = max(K, 384)
    X, tail = project(a, b, d["prices"], L)
    print("Beta moments and remainder checked", a, b, flush=True)
    tab = orders.run(exe, d)
    g = square.multipliers(K)
    w = d["weights"]
    D = sum(w) * orders.S**2
    r = [sum(a * b for a, b in zip(w, col, strict=True)) for col in zip(*tab)]
    lower = F(0)
    rem = tail + sum(map(abs, X[K:]))
    for j, (c, (x, y, t)) in enumerate(zip(r, g, strict=True)):
        l, h = sorted((X[j] + F(c * x, D * t), X[j] + F(c * y, D * t)))
        if not j:
            lower = l
        else:
            rem += max(-l, h)
    p = F(K, 1 << 40)
    tau = p * (2 + p)
    val = (lower - tau) / (1 + F(9, 5) * (rem + tau))
    print("Model lower bound times 10^17, floored", val * 10**17 // 1, flush=True)
    need(val > F("0.692020"))
    cap = bump(a, b, d["prices"])
    mass = (lower - tau - F(173, 250) * (1 + F(9, 5) * (rem + tau))) / cap
    print(
        "Peak upper times 10^10",
        -(-cap * 10**10 // 1),
        "mass lower times 10^8",
        mass * 10**8 // 1,
        flush=True,
    )
    need(mass > F(FLOORS[100 * a, 100 * b], 10**5))


if __name__ == "__main__":
    blob = (ROOT / "windows.json").read_bytes()
    print("windows.json", sha256(blob).hexdigest(), flush=True)
    entries = json.loads(blob)
    need([tuple(F(x) * 100 for x in d["range"]) for d in entries] == list(FLOORS))
    fd, name = tempfile.mkstemp(prefix="windows-down-")
    os.close(fd)
    try:
        orders.build(name)
        for entry in entries:
            verify(name, entry)
    finally:
        Path(name).unlink(missing_ok=True)
