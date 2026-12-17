"""First uniform bound by an exact expansion in the cosine basis."""

from fractions import Fraction as F
from math import comb
import forward
from angles import trigs, U

M = 8192
V = F(692007, 1000000)


def verify(data, table):
    k = data["K"]
    w = data["weights"]
    assert k == 512 and len(table) == len(w)
    assert all(len(row) == k for row in table)
    assert all(type(x) is int and x > 0 for x in w)
    total = sum(w) + data["eight"]
    den, d = forward.filter_scores(k)
    assert len(d) == k
    c = [F(0)] * (2 * k)
    for j, (col, multiplier) in enumerate(
        zip(zip(*table, strict=True), d, strict=True)
    ):
        c[2 * j + 1] = F(
            sum(a * b for a, b in zip(w, col, strict=True)) * multiplier,
            total * forward.S**2 * den,
        )
    b0, b1, b2, b3 = [
        F(q * data["eight"], total * data["scale"]) for q in data["response"]
    ]
    c[0] += b0 + b2 / 3
    c[1] += b1 + 3 * b3 / 5 - V
    c[2] += 2 * b2 / 3
    c[3] += 2 * b3 / 5
    curvature = sum(j * (j + 1) * abs(x) for j, x in enumerate(c)) / 2
    assert 0 < curvature < F(11, 10)
    # Cosine coefficients of P_n(cos theta). Fold both signs of the frequency.
    C = [comb(2 * j, j) for j in range(2 * k)]
    coeff = [0] * (2 * k)
    s = 4 ** (2 * k - 1)
    count = 0
    for n, x in enumerate(c):
        if not x:
            continue
        count += 1
        y = (x * U // 1) * 4 ** (2 * k - 1 - n)
        for j in range(n + 1):
            coeff[abs(n - 2 * j)] += y * C[j] * C[n - j]
    assert sum(coeff) == sum(x * U // 1 for x in c) * s
    coeff = [v // s for v in coeff]
    assert sum(map(abs, coeff)) < U
    cos, _ = trigs(M)
    grid = [cos(i) for i in range(2 * M)]
    error = max(hi - lo for lo, hi in grid)
    assert error * 10**16 < U
    values = [lo for lo, hi in grid]
    minimum = U**2
    active = [(i, b) for i, b in enumerate(coeff) if b]
    for j in range(M + 1):
        point = sum(a * values[(j * i) % (2 * M)] for i, a in active)
        minimum = min(minimum, point)
    interpolation = F(10, 8 * M * M) * curvature
    delta = F(k, 1 << 40)
    lower = (
        F(minimum, U**2)
        - F(error + count + 2 * k, U)
        - interpolation
        - delta * (2 + delta)
    )
    print(
        "Cosine lower bounds in units of 10^-15",
        "grid",
        minimum * 10**15 // U**2,
        "after errors",
        lower * 10**15 // 1,
        flush=True,
    )
    assert lower > F(6, 10**8)
    return lower
