"""Exact certificate of the block optimum for k=4, q=16.

Run python3 -BSO block_check.py using Python 3.11 or newer.
No gate complexity is assigned to the stipulated joint measurement.
"""

from fractions import Fraction as Q
from math import ceil, comb

K, QDEG = 4, 16
N = K * (2 * QDEG + 1)
L = N - 2 * K
P = Q(QDEG - 1, QDEG) ** (QDEG - 1) / QDEG
TAU2 = Q(L, N) ** L * Q(2 * K, N) ** (2 * K) / P ** (2 * K)
BEST = 260
CUT = 24


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def coefficients(n):
    """Two exact computations of the needed coefficients."""
    h = n - N
    result = []
    for r in range(CUT):
        a = sum(choose(h, r - K - t) * comb(K, t) * 2 ** (K - t) for t in range(K + 1))
        b = sum((-1) ** (K - t) * comb(K, t) * choose(h + 2 * t, r) for t in range(K + 1))
        require(a == b, (n, r, a, b))
        result.append(a)
    return result


def prefixes(n, r, values):
    require(1 <= r < L and 2 * r < n, (n, r))
    a, b = values[r], comb(n, r)
    for j in range(1, r + 1):
        a += (-1) ** j * values[r - j]
        b += (-1) ** j * comb(n, r - j)
        require(b > 0, (n, r, j, b))
        yield Q(abs(a), b) / P**K, j


def log_bounds(x):
    """Bound log x by a positive series at z=(x-1)/(x+1)."""
    require(x > 1, x)
    z = Q(x - 1) / (x + 1)
    terms = 16
    total = sum(2 * z ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return total, total + tail


def ceiling(cost):
    a, b = log_bounds(Q(2))
    c, d = log_bounds(Q(5, 4))
    lower = ceil(20000 * cost**2 * (5 * a + c))
    upper = ceil(20000 * cost**2 * (5 * b + d))
    require(lower == upper == 112098, (lower, upper))
    return lower


def verify():
    require(N == 132 and L == 124 and CUT == 6 * K, "input")
    middle_bound = (2 / P) ** K / comb(L - 1, 2 * K)
    require(middle_bound < Q(1, 1000), middle_bound)
    edge_bound = max(
        score for n in range(N, BEST + 1) for score, _ in prefixes(n, CUT - 1, coefficients(n))
    )
    require(edge_bound < Q(3, 1000), edge_bound)

    c = coefficients(BEST)
    require(c[0] == 0, c[0])
    maximum, r, h = max(
        (score, r, j) for r in range(1, CUT) for score, j in prefixes(BEST, r, c)
    )
    require((r, h) == (8, 1), (r, h))
    require(maximum == Q(c[8] - c[7], comb(BEST, 8) - comb(BEST, 7)) / P**K, maximum)
    require(123263715 < 10**8 * maximum < 123263716, maximum)
    opt = BEST * maximum**2
    require(Q("395.04") < opt < Q("395.05"), opt)
    require(509 * TAU2 <= opt < 510 * TAU2, TAU2)
    others = []
    for n in range(N, 510):
        c = coefficients(n)
        lower = max(next(prefixes(n, r, c))[0] for r in range(K, CUT))
        charge = n * lower**2
        if n == BEST:
            require(charge == opt, charge)
            continue
        require(charge > 396, (n, charge))
        others.append((charge, n))
    require(len(others) == 377, len(others))
    blocks = ceiling(maximum)
    require(BEST * blocks == 29145480, blocks)
    a, _ = log_bounds(Q(2))
    b, _ = log_bounds(Q(5, 4))
    rounded = blocks * BEST
    # For each other length the unrounded lower charge alone excludes a tie.
    competitor = min(Q(396), 510 * TAU2)
    require(20000 * competitor * (5 * a + b) > rounded, "rounded optimum")
    print("Block size", BEST, "two-row witness", (BEST - 8, 8))
    print("Exact absolute bound", maximum)
    print("Competing finite lengths checked", len(others))
    print("Smallest competing two-row lower bound at n =", min(others)[1])
    print("Every n >= 510 excluded by the one-atom test")
    print("Hoeffding blocks", blocks, "copies", BEST * blocks)


if __name__ == "__main__":
    verify()
