"""A diagonal weight for all dimensions when the first coefficient dominates."""

from fractions import Fraction as F
from array import array
from payoff import require, N, B, D, sqrt_upper
from pathlib import Path


def estimate(work):
    rows = (work / "gram").read_text().splitlines()
    l1 = F(5, 10**7)
    bound_h = F("1.74")
    rho = F(5, 6) * l1 * bound_h**2
    avg = 1 + F(5, 6) * l1**2
    alpha = F(".00024")
    # Empirical degree <=4 error and feature error are checked separately.
    polynomial = 4 * bound_h**3 * F(".000016") + 9 * F(".000008")
    cost = F(5, 6) * l1 * polynomial + rho**2 / (1 - rho) * (1 + alpha)
    assert cost < F(3, 10**10)
    x = F(".9")
    caps = []
    n = N * B * B
    for s, table in enumerate(("left", "right")):
        a = array("i")
        with (work / table).open("rb") as f:
            a.fromfile(f, N * D)
        require(a.itemsize == 4)
        peak = max(
            a[j] ** 2 + a[j + 1] ** 2 + a[j + 2] ** 2 for j in range(0, N * D, D)
        )
        require(peak <= bound_h**2 * B**2)
        side = [list(map(int, t.split())) for t in rows[s * (D + 1) : s * (D + 1) + D]]
        mean = F(sum(side[j][j] for j in range(3)), 3 * n)
        dispersion = sum(
            (F(side[max(i, j)][min(i, j)], n) - mean * int(i == j)) ** 2
            for j in range(3)
            for i in range(3)
        )
        require(dispersion <= l1**2)
        cross = sqrt_upper(F(sum(t * t for row in side[3:] for t in row[:3]), n * n))
        off = cross + (1 + alpha) * rho / (1 - rho)
        others = (1 + alpha) / (1 - rho)
        require(mean > F(".99999"))
        pair = []
        for c in (x, F(".68")):
            gap = mean - c * others
            require(gap > 0)
            pair.append(avg * (mean + cost + c * off**2 / gap))
        caps.append(pair)
    high, base = [(a + b) / 2 for a, b in zip(*caps, strict=True)]
    print("Two vector caps", float(high), float(base))
    require(high <= F(".999999880") and base <= F(".999999876"))


if __name__ == "__main__":
    estimate(Path.cwd())
