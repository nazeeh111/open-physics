"""Price Pokutta's regular polygons with new weights for the degree-eleven kernel."""

import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from subprocess import run

from geometry import LAM

PI = F(314159265358979323846264338327, 10**29)


def floor(x):
    return x.numerator // x.denominator


def need(ok, msg="polygon replay"):
    if not ok:
        raise ValueError(msg)


HERE = Path(__file__).resolve().parent
S = 1 << 92
N = 3585
U = 10**8
RMIN = F(691, 2000)
GOAL = F(691928761, 10**9)


def cosnode(x):
    if not x:
        return S
    theta = x * PI
    p = F(1)
    term = F(1)
    for k in range(1, 24):
        term *= -(theta**2) / ((2 * k - 1) * (2 * k))
        p += term
    y = floor(p * S)
    # Width 3/S accounts for the pi bracket and Taylor remainder.
    need(0 < y < S and 100 * (y + 2) ** 2 < 99 * S * S)
    return y


def leg(x):
    if not x:
        return [S] * (N + 1), S
    u = cosnode(x)
    z = [S, u]
    for k in range(1, N):
        z.append(((2 * k + 1) * u * z[-1] - k * S * z[-2]) // ((k + 1) * S))
    need(max(map(abs, z)) <= 2 * S)
    # scalar error <=100 k / S. Enlarge the final quadratic by 10^-16.
    a, b = z[-2:]
    e = a * a + b * b - (2 * a * b * u // S) + S * S // 10**16
    upper = 1 + isqrt(e * S * S // (S * S - (u + 2) ** 2))
    return z, upper


def entries(q):
    data = []
    denom = []
    alpha = [{}, {}]
    for key, row in q.items():
        r = int(key[1:])
        t = {"s": -1, "b": 0, "d": 1}[key[0]]
        data.append(" ".join(str(v) for v in [r, t, len(row), *row]))
        denom.append(r * (1 + (t >= 0)))
        m = (r - 1) // 2
        for i, a in enumerate(row):
            need(type(a) is int and abs(a) <= U)
            if not a:
                continue
            x = F(i + 1, r) if i < m else F(2 * (i - m) + t, 2 * r)
            need(0 <= x < F(1, 2))
            for b in range(2):
                alpha[b][x] = alpha[b].get(x, 0) + (a if i < m or b == 0 else -a)
    return data, denom, alpha


def price(exe):
    d = json.loads((HERE / "polygons.json").read_bytes())
    q = d["co"]
    a = d["offset"]
    b = d["slope"]
    need(type(a) is int and type(b) is int and min(a, b) > 0)
    shapes, den, W = entries(q)
    p = run(
        [exe],
        input="\n".join(shapes) + "\n",
        check=True,
        capture_output=True,
        text=True,
    )
    maxima = list(map(int, p.stdout.split()))
    cost = F(a, U) + sum(F(n, r * U) for n, r in zip(maxima, den, strict=True))
    need(cost == F(53279524261, 96096000000) and b == 38392636)
    need(cost + 3 * b * RMIN**2 / U < GOAL)
    Z = {x: leg(x) for x in W[0]}
    for sign, h in zip((1, -1), W):
        tail = a * S + sum(u * S if x == 0 else -abs(u) * Z[x][1] for x, u in h.items())
        need(tail > 0)
        lower = [a * S] * (N + 1)
        if sign == 1:
            lower[1] += b * S
        for x, u in h.items():
            v = Z[x][0]
            for k in range(1, N + 1, 2):
                lower[k] += u * v[k] - abs(u) * 100 * k
        for k in range(1, N + 1, 2):
            need(lower[k] >= (sign * LAM[k // 2] * S * U if k < 12 else 0), (sign, k))
    print("Polygon maxima", *maxima, flush=True)
    print("Small moment price", cost, "upper", cost + 3 * b * RMIN**2 / U, flush=True)
