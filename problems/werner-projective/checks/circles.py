"""Independent small-moment replay. Read numerical weights from a pinned zip."""

import os
from ast import Assign, Name, literal_eval, parse
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
U = 10**8
D = 1 << 120
L = 3601


def pi_at_scale():
    def atan(q):
        return sum((-1) ** j * F(1, (2 * j + 1) * q ** (2 * j + 1)) for j in range(70))

    y = 16 * atan(5) - 4 * atan(239)
    r = F(20, 5**141)
    lo = int(D * (y - r))
    assert int(D * (y + r)) == lo
    return lo


PI = pi_at_scale()


@lru_cache(None)
def cosine(k, q):
    if k > q:
        return cosine(2 * q - k, q)
    if 2 * k > q:
        return -cosine(q - k, q)
    if k == 0:
        return D
    if 2 * k == q:
        return 0
    value = term = D
    for j in range(1, 51):
        term = term * (PI * k) ** 2 // ((q * D) ** 2 * (2 * j - 1) * (2 * j))
        value += (-1) ** j * term
    return value


def read_numbers(archive):
    # No import of upstream programs. Only read the literal lag dictionary.
    nodes = parse(archive.read("polygons.py")).body
    m = {
        n.targets[0].id: n.value
        for n in nodes
        if isinstance(n, Assign) and isinstance(n.targets[0], Name)
    }
    assert literal_eval(m["BASE"]) == 5229991
    z = literal_eval(m["LAGS"])
    assert len(z) == 13
    return z


def prices(lags):
    text = []
    denom = []
    for k, a in lags.items():
        r = int(k[1:])
        shift = {"s": -1, "b": 0, "d": 1}[k[0]]
        text.append(" ".join(map(str, [r, shift, len(a)] + a)))
        denom.append(r * (2 if shift >= 0 else 1))
    with TemporaryDirectory(prefix="werner-words-", ignore_cleanup_errors=True) as tmp:
        exe = Path(tmp) / "words"
        run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++20",
                ROOT / "words.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        p = run(
            [exe],
            check=True,
            input="\n".join(text) + "\n",
            capture_output=True,
            text=True,
        )
    nums = list(map(int, p.stdout.split()))
    return sum(F(n, d) for n, d in zip(nums, denom, strict=True))


def weights(lags, phase):
    coeff = {(0, 1): 5229991}
    for key, row in lags.items():
        r = int(key[1:])
        m = (r - 1) // 2
        for i, x in enumerate(row):
            if i < m:
                angle = F(i + 1, r)
            else:
                x *= phase
                angle = F(2 * (i - m) + int(key[0] == "d"), 2 * r)
            k = angle.as_integer_ratio()
            coeff[k] = coeff.get(k, 0) + x
    assert all(0 <= 2 * j < q for j, q in coeff)
    # For odd n>L, |P_n(cos(j*pi/q))|^2 <= q/((3*n-1)*j) for j>0.
    tail = D * coeff[(0, 1)] - sum(
        abs(x) * (1 + isqrt(q * D * D // ((3 * (L + 2) - 1) * j)))
        for (j, q), x in coeff.items()
        if j
    )
    assert tail > 0
    norm = sum(abs(x) for x in coeff.values())
    b = [
        sum(x * cosine(k * j % (2 * q), q) for (j, q), x in coeff.items())
        for k in range(L + 1)
    ]
    c = [D]
    binomial = 1
    for j in range(1, L + 1):
        binomial = binomial * (4 * j - 2) // j
        c.append((D * binomial) >> (2 * j))
    out = []
    for n in range(1, L + 1, 2):
        s = 2 * sum(c[j] * c[n - j] * b[n - 2 * j] for j in range((n + 1) // 2))
        lower = s - (n + 1) * 512 * norm * D**2
        if n >= 15:
            assert lower >= 0
        if n <= 21:
            out.append(F(lower, D**3 * U))
    return out


def verify(archive, multipliers):
    lags = read_numbers(archive)
    price = (5229991 + prices(lags)) / U
    assert price == F(441748986381, 800800000000)
    print("Polygon prices agree. Total", price, flush=True)
    plus, minus = (weights(lags, phase) for phase in (1, -1))
    cost = F(0)
    for c, x, y in zip(multipliers, plus[1:], minus[1:], strict=True):
        k = c * F(999937, 10**6)
        cost = max(cost, k - x, -k - y)
    assert 1 - plus[0] > cost and minus[0] > -1
    bound = price + cost + (1 - plus[0] - cost) * F(584, 1000) ** 2
    assert bound < F("0.691273")
    print("Small first moment upper scaled by 10^15", -(-bound * 10**15 // 1))
