"""Price Pokutta's regular polygons with new weights and check the angular comparison."""

import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from subprocess import run

from payoff import N as POINTS, K, DEG, require, sqrt_upper

PI = F(314159265358979323846264338327, 10**29)


def floor(x):
    return x.numerator // x.denominator


def need(ok, msg="polygon replay"):
    if not ok:
        raise ValueError(msg)


HERE = Path(__file__).resolve().parent
S = 1 << 92
N = 3585
U = 10**11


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


def legendre(n):
    rows = [[F(1)], [F(0), F(1)]]
    for j in range(1, n):
        rows.append(
            [
                ((2 * j + 1) * x - j * y) / (j + 1)
                for x, y in zip([F(0)] + rows[-1], rows[-2] + [F(), F()], strict=True)
            ]
        )
    return rows


def convolution(a, b):
    out = [F()] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def integral(a):
    return sum(F(a[i], i + 1) for i in range(0, len(a), 2))


def filter_at(r):
    require(len(r) == 19)
    P = legendre(25)
    poly = [
        sum(o[i] * v for o, v in zip(P[:19], r, strict=True) if i < len(o))
        for i in range(19)
    ]
    gg = convolution(poly, poly)
    denom = integral(gg)
    require(denom > 0)
    return {l: integral(convolution(gg, P[l])) / denom for l in DEG}


def reference(axes):
    require(len(axes) == 257)
    den = sum((4 * j + 1) * v * v for j, v in enumerate(axes))
    mu = (
        sum(
            F(((2 * j + 1) * v + (2 * j + 2) * w) ** 2, 4 * j + 3)
            for j, (v, w) in enumerate(zip(axes, axes[1:] + [0], strict=True))
        )
        / den
    )
    beta = F(".898") + F(".102") * mu / F(".9994182859735758") ** 2
    cs = [
        0,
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
    ]
    ds = [
        1000003068136,
        1000018193159,
        1000045076801,
        1000083421887,
        1000132929009,
        1000193296174,
        1000264218596,
        1000345388508,
        1000436494971,
        1000537223693,
        1000647256837,
    ]
    require(F("1.0000507679") < beta < F("1.001"))
    return {
        2 * i + 1: F(a * b, 10**15 * ds[0]) / beta if i else F(1)
        for i, (a, b) in enumerate(zip(cs, ds, strict=True))
    }


def shift(weights):
    r, nu, jump, c = F(".715"), F(".00042"), F(".009"), 11
    l0, l1 = F(".00362"), F(".00390")
    energy = [l * (l + 1) for l in DEG]
    v = [(2 * l + 1) * k * k for l, k in zip(DEG, K, strict=True)]
    f = sqrt_upper(sum(v))
    g = sqrt_upper(sum(a * e for a, e in zip(v, energy, strict=True)) / 2)
    h2 = sum(a * (e + c) ** 2 for a, e in zip(v, energy, strict=True))
    w = sqrt_upper(h2) / F("14.3")
    drift = (r + nu) * (r + l0 * w / 2)
    fix = (r + nu) * (nu + l0 / (2 * w)) * h2
    t = 12
    dg = [drift * ((e + c) * k) ** 2 / (2 * t) for k, e in zip(K, energy, strict=True)]
    z = max(2 * q / abs(k) / POINTS for q, k in zip(dg, K, strict=True))
    y = F("1.0003")
    both = max(y, 1 + z * y)
    budget = (
        both * (jump * g + c * (l1 + nu * f) + F(".458"))
        + fix * both**2 / (2 * t)
        + F(t, 2)
    )
    correction = max(dg) * (2 + z * y) * z * y
    rho = filter_at(weights)
    goal = {1: {}, -1: {}}
    for l, k, q in zip(DEG, K, dg, strict=True):
        b = 1 - r * c * rho[l] / POINTS
        require(0 <= b <= 1)
        for s in goal:
            goal[s][l] = s * b * b * k + 2 * q / POINTS
    return goal, (2 * budget + correction) / POINTS


def price(exe):
    d = json.loads((HERE / "polygons.json").read_bytes())
    ref = reference(d["axes"])
    goal, add = shift(d["filter"])
    shapes, den, W = entries(d["co"])
    result = run(
        [exe],
        input="\n".join(shapes) + "\n",
        check=True,
        capture_output=True,
        text=True,
    )
    scores = list(map(int, result.stdout.split()))
    require(d["base"] > 0 and d["offset"] > 0)
    cap = F(d["offset"], U) + sum(F(u, t * U) for u, t in zip(scores, den, strict=True))
    cap += F(d["base"], U) * F(".6923157") + add
    print("Prices", scores, "total", float(cap), "allowance", float(add), flush=True)
    Z = {x: leg(x) for x in W[0]}
    for s, h in zip((1, -1), W):
        tail = d["offset"] * S + sum(
            u * S if not x else -abs(u) * Z[x][1] for x, u in h.items()
        )
        require(tail > 0, ("tail", s, float(F(tail, U * S))))
        lower = [d["offset"] * S] * (N + 1)
        for x, u in h.items():
            v = Z[x][0]
            for k in range(1, N + 1, 2):
                lower[k] += u * v[k] - abs(u) * 100 * k
        margin = min(lower[27 : N + 1 : 2])
        for k in range(1, 26, 2):
            delta = (
                lower[k] + s * d["base"] * S * ref.get(k, 0) - goal[s].get(k, 0) * S * U
            )
            require(delta > 0, ("coefficient", k, s, float(delta / S / U)))
            margin = min(margin, delta)
        require(margin > 0)
        print(
            "Spectral sign, margin and tail",
            s,
            float(F(margin, S * U)),
            float(F(tail, S * U)),
        )
    require(cap < F(".69443951"))
    return cap


if __name__ == "__main__":
    price(Path.cwd() / "words")
