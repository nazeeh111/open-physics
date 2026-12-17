"""Direct cosine expansion of the error polynomial and a global second derivative bound."""

from fractions import Fraction as F
from math import comb

from angles import trigs, U
import forward

M = 2048
A = F(69433543443027, 10**14)
E = F(10485, 10**7)


def verify(data, table):
    k = data["K"]
    assert k == 512 and data["slope"] == A * 10**14
    w = data["weights"]
    assert len(w) == len(table) and all(len(row) == k for row in table)
    assert all(type(x) is int and x > 0 for x in w)
    norm = sum(w) * forward.S**2
    den, d = forward.filter_scores(k)
    assert len(d) == k
    c = [
        F(sum(a * b for a, b in zip(w, col)) * h, norm * den)
        for col, h in zip(zip(*table), d)
    ]
    c[0] -= A
    curvature = sum((2 * j + 1) * (j + 1) * abs(x) for j, x in enumerate(c))
    assert curvature < 2
    # For l=2j+1 the coefficient of cos((2i+1)t) is
    # 2*C(j-i)*C(j+i+1)/4^l. Convert the complete polynomial at a common scale.
    C = [comb(2 * i, i) for i in range(2 * k)]
    coeff = [0] * k
    s = 4 ** (2 * k - 1)
    for j, x in enumerate(c):
        y = (x * U // 1) * 2 * 4 ** (2 * (k - 1 - j))
        for i in range(j + 1):
            coeff[i] += y * C[j - i] * C[j + i + 1]
    assert sum(coeff) == sum(x * U // 1 for x in c) * s
    coeff = [v // s for v in coeff]
    assert sum(map(abs, coeff)) < U
    cosine, _ = trigs(2 * M)
    grid = [cosine(i) for i in range(4 * M)]
    error = max(hi - lo for lo, hi in grid)
    assert error < U // 10**16
    values = [lo for lo, hi in grid]
    maximum = 0
    for j in range(M + 1):
        v = sum(a * values[(j * (2 * i + 1)) % (4 * M)] for i, a in enumerate(coeff))
        maximum = max(maximum, abs(v))
    interpolation = F(10, 32 * M**2) * curvature
    delta = F(k, 2**40)
    total = (
        F(maximum, U * U) + F(error + 2 * k, U) + interpolation + delta * (2 + delta)
    )
    print(
        "Cosine check in units of 10^-15",
        "mesh",
        -(-maximum * 10**15 // (U * U)),
        "interpolation",
        -(-interpolation * 10**15 // 1),
        "total",
        -(-total * 10**15 // 1),
        flush=True,
    )
    assert total < E
    return total
