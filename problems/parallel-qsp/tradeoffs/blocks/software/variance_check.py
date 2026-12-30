"""Exact worst variance of the four-slot beta score at 1200 copies.

Run python3 -BSO variance_check.py. See variance.tex for the reduction to
these finite comparisons. This program uses integer and Fraction arithmetic.
"""

from fractions import Fraction as Q
from itertools import pairwise
from math import comb, lcm

N = 1200
L = 124  # smallest cycle length
SCALE = Q(16**64, 15**60)
EPS = Q(1, 200)
V_LO = Q("0.0175297867247391287")
V_HI = Q("0.0175297867247391288")
G_LO = Q("45.917401591998")
G_HI = Q("45.917401591999")


def require(condition, evidence):
    if not condition:
        raise ArithmeticError(evidence)


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def coeff(n, r, k):
    """Coefficient of z^r in (1+z)^(n-33k) (2z+z^2)^k."""
    return sum(comb(k, t) * 2 ** (k - t) * choose(n - 33 * k, r - k - t) for t in range(k + 1))


def check_prefix(c, b, j, bound, n):
    """Every signed prefix through h=1,...,j, by cross multiplication."""
    x, y = c[j], b[j]
    ratio = bound / SCALE
    for h in range(1, j + 1):
        sign = -1 if h % 2 else 1
        x += sign * c[j - h]
        y += sign * b[j - h]
        require(y > 0 and abs(x) * ratio.denominator < y * ratio.numerator, ("prefix", n, j, h))


def check_shapes():
    # Deficit >= min(124,ceil(n/2)). Start with the middle-diagram bound.
    require(16 * SCALE < EPS * comb(123, 8), "middle")
    c = [coeff(132, j, 4) for j in range(L)]
    b = [comb(132, j) for j in range(L)]
    for n in range(132, N):
        j = min(L, (n + 1) // 2) - 1
        check_prefix(c, b, j, EPS, n)
        # Multiply both generating functions by 1+z.
        for i in range(L - 1, 0, -1):
            c[i] += c[i - 1]
            b[i] += b[i - 1]
    for j in range(L):
        require(c[j] == coeff(N, j, 4) and b[j] == comb(N, j), ("Pascal", j))
        if j:
            check_prefix(c, b, j, Q(1) if j < 116 else Q(1, 50), N)
    require(c[0] == 0, "single row")

    # For a fixed largest entry <= 2/3, sum long rows and long columns.
    rare = sum(
        b[j] * ((N - j + 1) * Q(2, 3) ** (N - j) + Q(1, 2) ** (N - j - 1)) for j in range(L)
    )
    require(N * (EPS**2 + rare) < 1, "no dominant eigenvalue")
    # For r>=124 through n/2, group all outcomes by their row deficit.
    residual = sum(b[:116]) + Q(1, 50) ** 2 * sum(b[116:])
    require(N * (EPS**2 + residual / comb(N, L)) < 1, "large label count")
    require(N * Q(8, 9) ** (N // 2) < 1, "large binomial tail")


def coefficients():
    """Recover 601 scores by differencing the mean and compute the full variance."""
    D = {}
    for j in range(5):
        D[4 + j] = D[128 - j] = comb(4, j) * 2 ** (4 - j)
    square = {}
    for i, a in D.items():
        for j, b in D.items():
            square[i + j] = square.get(i + j, 0) + a * b
    total, last = 0, 0
    values = []
    for r in range(N // 2 + 1):
        a = sum(u * choose(N - 132, r - i) for i, u in D.items())
        b = sum(u * choose(N - 264, r - i) for i, u in square.items())
        size = comb(N, r)
        dim = size - choose(N, r - 1)
        score = SCALE * (a - last) / dim
        total += dim * score**2
        last = a
        q = N * (total - SCALE**2 * b) / size
        require(abs(q) < 60, ("binary coefficient", r))
        values.append(q)
        if r == 4:
            d2 = comb(N, 2) - N
            gap = Q(dim * d2, 2 * size**2) * score**2
            tail = Q(16 * N * comb(N, L), 3 * size * 39 ** (L - 4))
            require(gap > Q(1, 10**12) and tail < Q(1, 10**26), "strict Jensen gap")
    require(4 * (N - L) < 39 * (L + 1), "tail ratio from r=124")
    return values + values[-2::-1]


def evaluate(v, nums, den):
    """Return G(v) and the sign numerator of G'(v) for 0<v<1."""
    a, b = v.numerator, v.denominator
    w = (b - a) ** N
    val = change = 0
    for r, x in enumerate(nums):
        term = w * x
        val += term
        change += (b * r - N * a) * term
        if r < N:
            w, rem = divmod(w * a * (N - r), (b - a) * (r + 1))
            require(not rem, ("binomial weight", r))
    return Q(val, den * b**N), change


def check_maximum(nums, den):
    require(len(nums) == N + 1 and 0 < V_LO < V_HI < Q(1, 40), "bracket")
    dif = [y - x for x, y in pairwise(nums)]
    for k in range(N):
        sign = (dif[0] > 0) - (dif[0] < 0)
        expected = 0 if k < 3 else 1 if k <= 840 else -1
        require(sign == expected, ("derivative sign", k))
        dif = [39 * x + y for x, y in pairwise(dif)]
    val, left = evaluate(V_LO, nums, den)
    _, right = evaluate(V_HI, nums, den)
    require(left > 0 > right, "derivative bracket")
    require(G_LO < val and val + 120 * N * (V_HI - V_LO) < G_HI, "value bracket")


def integers(values):
    den = lcm(*(v.denominator for v in values))
    nums = [v.numerator * (den // v.denominator) for v in values]
    return nums, den


def check_outer(nums, den):
    # z=v/(1-v) >= 1/39. Drop the strictly positive terms for r>=124
    # in (1+z)^n (40-P(v)), then translate by z=t+1/39.
    diffs = [(40 * den - x) * 39 ** (L - 1 - r) for r, x in enumerate(nums)]
    for k in range(L):
        val = sum(comb(N - k, r - k) * diffs[r] for r in range(k, L))
        require(val > 0, ("outer", k))


def slope(x):
    return SCALE * x**123 * (1 - x * x) ** 3 * (124 - 132 * x * x)


def check_propagation():
    v = Q(17324, 10**6)
    risk = v * (1 - v) * (slope(v) - slope(1 - v)) ** 2
    require(risk > Q("45.2361"), "derivative variance witness")
    require((N - 1) * (G_HI - Q("45.2361")) < 817, "propagated constant")


def main():
    check_shapes()
    nums, den = integers(coefficients())
    check_outer(nums[:L], den)
    check_maximum(nums, den)
    check_propagation()
    print("Verified the shape bounds and strict binary comparison at n=1200.")
    print("Derivative signs are zero at 0..2, positive at 3..840, negative at 841..1199.")
    print("0.0175297867247391287 < smaller eigenvalue < 0.0175297867247391288")
    print("45.917401591998 < largest value of n Var < 45.917401591999")
    print("For n >= 1200 the excess over V_* is at most 817/(n-1).")


if __name__ == "__main__":
    main()
