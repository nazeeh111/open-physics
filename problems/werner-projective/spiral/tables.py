"""Check the polynomial moments, the table comparison, and two spectral budgets."""

from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from payoff import N, K, DEG, B, require, sqrt_upper, extend
from rank import ERR


def scalar_grams(work):
    data = iter((work / "gram").read_text().splitlines())

    def matrix(n):
        a = [[0] * n for _ in range(n)]
        for i in range(n):
            row = list(map(int, next(data).split()))
            require(len(row) == i + 1)
            for j, t in enumerate(row):
                a[i][j] = a[j][i] = t
        return a

    q = N * B * B
    bounds = []
    for k in range(2):
        G = matrix(265)
        # A is the centered Gram matrix. The C++ program bounds
        # ||floor(A^2 / 2^26)^2||_infinity.
        upper = int(next(data))
        require(0 < upper)
        a = F((isqrt(upper) + 1 + 265) * (1 << 26), q * q)
        require(a < F(24, 100000) ** 2)
        first = max(F(sum(abs(y) for y in row[:3]), q) for row in G[:3])
        link = F(sum(v * v for row in G[:3] for v in row[3:]), q * q)
        tau = F("1.000000225")
        require(
            tau > first
            and (tau - first) * (tau - F(".9") * F("1.00024")) >= F(".9") * link
        )
        bounds.append((float(sqrt_upper(a)), float(first), float(link)))
    low = []
    tags = [abs(v) for v in extend(K)[:78]]
    for k in range(2):
        G = matrix(78)
        radius = max(
            a * sum(b * abs(t) for b, t in zip(tags, row, strict=True))
            for a, row in zip(tags, G, strict=True)
        )
        low.append(sqrt_upper(radius / (N * (1 << 64))))
    require(next(data, None) is None)
    print("Centered Gram bound, first block and squared link", bounds, flush=True)
    return low


def diagnostics(work):
    low = scalar_grams(work)
    v, w = F(), F()
    tail, whole, first = F(), F(), F()
    lines = iter((work / "harm").read_text().splitlines())
    for l in range(1, 71):
        if l % 2 and l not in DEG:
            continue
        tag, n, *a = next(lines).split()
        r = [int(o) for o in a]
        require(int(n) == l)
        # Contraction of the fixed-direction raising map.
        error = sqrt_upper(F(2 * l + 1)) * (l * 48 * 12 * F(1, 1 << 58) + F(1, 1 << 41))
        if l % 2:
            require(tag == "err" and len(r) == 2 and min(r) >= 0)
            e = sqrt_upper(F(max(r), N * (1 << 84))) + error
            if l == 1:
                require(e <= F(16, 10**6))
            whole += e * e
            if l <= 15:
                require(e <= F(52, 10**6))
                first += e * e
            if l > 11:
                tail += (e * K[DEG.index(l)]) ** 2
        else:
            require(tag == "even" and len(r) == 2 * l + 1)
            e = sqrt_upper(F(sum(q * q for q in r), N * N * (1 << 84))) + error
            v += e * e
            w += (N * e / (l * (l + 1))) ** 2
            if l % 4 == 0 and l // 4 in DEG[1:8]:
                require(v < F(ERR[DEG.index(l // 4)], 10**6) ** 2)
            if l == 50:
                require(w < F("0.00362") ** 2)
            if l == 60:
                require(w < F("0.00390") ** 2)
    require(next(lines, None) is None)
    require(v < F("0.00011") ** 2)
    require(first < F("0.000105") ** 2 and whole < F("0.00075") ** 2)
    # Error per low block, including the shift from 42 to 32 bits.
    e0 = sqrt_upper(
        sum(
            (
                sqrt_upper(F(2 * l + 1))
                * (l * 48 * 12 * F(1, 1 << 58) + F(1, 1 << 41) + F(1, 1 << 32))
            )
            ** 2
            for l in DEG[:6]
        )
    )
    high = (max(low) + e0) ** 2 + tail
    require(high < (F("0.458") / N) ** 2)
    print(
        "Moment norm through 70",
        float(sqrt_upper(v)),
        "weighted error times n",
        float(N * sqrt_upper(high)),
    )


if __name__ == "__main__":
    diagnostics(Path("."))
