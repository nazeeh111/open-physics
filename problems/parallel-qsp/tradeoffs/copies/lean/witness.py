"""Compute the rational witness used by CopyBound.lean without floating point.

The two integers sharing an edge use a pivot and summation in both
directions. The pivot may be chosen arbitrarily, subject to the finite
bounds checked in the proof. The bisection and search used to find the
witness are unnecessary for replay.
"""

from fractions import Fraction as F

N = 1692800
B = 10**15
U = 2**88
W = (
    1192232,
    7393046,
    29627739,
    90528578,
    219669318,
    431211891,
    692373701,
    915443824,
    1000000000,
    902673252,
    671357543,
    408823186,
    201758042,
    79465395,
    24398822,
    5586067,
    814371,
)


def accept(ok, hint):
    if not ok:
        raise ValueError(hint)


def num(z):
    return 16**64 * (z**124 * (B**2 - z**2) ** 4 + (B - z) ** 124 * (B**2 - (B - z) ** 2) ** 4)


def den():
    return 15**60 * B**132


def coordinate(i):
    limit = F(502, 1000) + (i - 8) * (F(1, 50) + F(1, 10**10))
    lo, hi = 97 * B // 100, 99 * B // 100
    while lo + 1 < hi:
        m = (lo + hi) // 2
        if num(m) * limit.denominator >= limit.numerator * den():
            lo = m
        else:
            hi = m
    return B - lo


def run(a, t, j, upper):
    c = B - a
    z = U * (N + 1) if upper else 0
    for k in reversed(range(j, j + t)):
        d = (k + 1) * c
        z = U + ((N - k) * a * z + (d - 1 if upper else 0)) // d
    return z


def reciprocal(a, t, j):
    c = B - a
    accept(0 < a < B and t <= j and j + t + 1 <= N, "strip")
    accept((N + 1) * a // B <= j + t and (N + 1) * c // B <= N - j + t, "modes")
    return run(a, t, j, True) + run(c, t, N - j, True) - U


def edge(i, t, j, coords):
    a, b = coords[i : i + 2]
    p, q = W[i : i + 2]
    d = reciprocal(a, t, j)
    e = reciprocal(b, t, j)
    u = min(p * U**2 // d, q * U**2 // e)
    v = min(
        p * U**2 * (N - j) * a // (d * (j + 1) * (B - a)),
        q * U**2 * (N - j) * b // (e * (j + 1) * (B - b)),
    )
    low = run(B - b, t, N - j, False)
    high = run(a, t, j + 1, False)
    return d, e, low, high, u * low + v * high


def pivot(i, t, coords):
    a, b = coords[i : i + 2]
    lo = (N + 1) * a // B
    hi = (N + 1) * b // B
    while lo + 1 < hi:
        j = (lo + hi) // 2
        x, y = reciprocal(a, t, j), reciprocal(b, t, j)
        if W[i] * y >= W[i + 1] * x:
            lo = j
        else:
            hi = j
    return lo


def witness(t=1792):
    coords = [coordinate(i) for i in range(len(W))]
    accept(
        all(50 * num(b) > 50 * num(a) + den() for a, b in zip(coords, coords[1:])), "target gap"
    )
    pivots = [pivot(i, t, coords) for i in range(len(W) - 1)]
    data = [edge(i, t, j, coords) for i, j in enumerate(pivots)]
    risk = F(sum(v[-1] for v in data), U**2 * sum(W))
    return coords, pivots, data, risk


if __name__ == "__main__":
    coords, pivots, data, risk = witness()
    for i, j in enumerate(pivots):
        print(i, coords[i], j, *data[i])
    print("Last success numerator", coords[-1])
    print("Certified Bayes bound", risk)
    print("Floor at 1e-10 resolution", risk * 10**10 // 1)
    accept(risk > F(1, 20), "strict exclusion")
