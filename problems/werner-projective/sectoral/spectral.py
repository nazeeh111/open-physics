"""Second spectral certificate via the Laurent coefficients of Legendre polynomials."""

import json
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
from subprocess import run

ROOT = Path(__file__).resolve().parent
SIZE = 4095
S = 1 << 108


def check(b):
    if not b:
        raise ValueError("spectral replay failed")


def mypi():
    #  pi/4 = arctan(1/2) + arctan(1/3).
    a = sum(
        Q((-1) ** j, (2 * j + 1) * r ** (2 * j + 1)) for j in range(70) for r in [2, 3]
    )
    t = int(a * 4 * S)
    check(t == int((4 * a + Q(8, 2**141)) * S))
    return t


PI = mypi()


@lru_cache(None)
def cc(j, r):
    if j > r:
        return cc(2 * r - j, r)
    if 2 * j > r:
        return -cc(r - j, r)
    if 2 * j == r:
        return 0
    if j == 0:
        return S
    h = c = S
    for k in range(2, 58, 2):
        h = -h * (PI * j) ** 2 // ((S * r) ** 2 * k * (k - 1))
        c += h
    return c


def coefficients():
    h = S
    z = 1
    out = [h]
    for k in range(1, SIZE + 1):
        z = z * (4 * k - 2) // k
        out.append((z * h) >> (2 * k))
    return out


C = coefficients()


def value(k, cos):
    t = 2 * sum(C[j] * C[k - j] * cos[k - 2 * j] for j in range((k + 1) // 2))
    if k % 2 == 0:
        t += C[k // 2] ** 2 * cos[0]
    return t


def summary(exe, cubic=False):
    name = "octet.json" if cubic else "polygons.json"
    data = json.loads((ROOT / name).read_bytes())
    conf = []
    sizes = []
    for k, a in data["co"].items():
        n = int(k[1:])
        mid = (n - 1) // 2
        shift = ["s", "b", "d"].index(k[0]) - 1
        length = mid + (0 if shift < 0 else (n + 1 - shift) // 2)
        check(len(a) == length)
        conf.append(" ".join(map(str, [n, shift, *a])))
        sizes.append(n if shift < 0 else 2 * n)
    result = run(
        [exe], input="\n".join(conf) + "\n", check=True, text=True, capture_output=True
    )
    values = list(map(int, result.stdout.split()))
    cost = data["offset"] + sum(Q(y, n) for n, y in zip(sizes, values, strict=True))
    if cubic:
        check(
            data["slope"] == 35620000
            and cost / 10**8 == Q(77200950997, 136500000000) < Q(".5656")
        )
        check(list(data["co"]) == ["s" + str(i) for i in range(7, 15)])
    else:
        check(data["slope"] == 38392636)
        check(cost / 10**8 == Q(53279524261, 96096000000))
        check((cost + 3 * data["slope"] * Q(691, 2000) ** 2) / 10**8 < Q("0.691928761"))
    print("Cyclic word values", *values, flush=True)
    for mult in [1] if cubic else [1, -1]:
        lag = {Q(0): data["offset"]}
        for k, a in data["co"].items():
            n = int(k[1:])
            for i, w in enumerate(a):
                if not w:
                    continue
                r = (n - 1) // 2
                if i < r:
                    angle = Q(i + 1, n)
                else:
                    angle = Q(2 * i - 2 * r + (k[0] == "d"), 2 * n)
                    w *= mult
                check(0 <= angle < Q(1, 2))
                lag[angle] = lag.get(angle, 0) + w
        bound = sum(map(abs, lag.values()))
        tail = S * lag.pop(Q(0))
        comb = [tail] * (SIZE + 1)
        for a, w in lag.items():
            p, q = a.as_integer_ratio()
            row = [cc(j * p % (2 * q), q) for j in range(SIZE + 1)]
            comb = [x + w * y for x, y in zip(comb, row)]
            u = Q(value(SIZE - 1, row), S**3)
            v = Q(value(SIZE, row), S**3)
            check(abs(u) < 2 and abs(v) < 2)
            # E_x is nonincreasing and is at least (1-x^2) P_l(x)^2.
            top = u * u + v * v - 2 * u * v * Q(row[1], S) + Q(1, 10**18)
            bot = 1 - Q(row[1] + 1000, S) ** 2
            check(top > 0 and bot > 0)
            tail -= (1 + isqrt(int(S * S * top / bot))) * abs(w)
        check(tail > 0)
        kernel = [100000000, -67987023, 49052272, -25632610, 9223060, -1777802]
        for k in range(1, SIZE + 1, 2):
            price = value(k, comb) - (k + 1) * 2000 * bound * S * S
            if cubic:
                check(price >= S**3 * {1: 64380000, 3: 70000000}.get(k, 0))
                continue
            if k == 1:
                check(price >= (60000000 if mult == 1 else 0) * S**3)
            if k in (3, 5):
                check(price >= 0)
            if k == 1 and mult == 1:
                price += data["slope"] * S**3
            check(price >= (S**3 * mult * kernel[k // 2] if k <= 11 else 0))
        print("Spectral comparison and tail checked for phase", mult, flush=True)
