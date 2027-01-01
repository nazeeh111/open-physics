"""Exact checks of finite identities in the estimates from individual loss.

Run python3 -BSO pressure.py with the standard library.
These tests do not certify the analytic estimates or the limiting errors.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

counts = Counter()
rng = Random(128141)


def verify(condition, label):
    if not condition:
        raise ArithmeticError(label)
    counts[label] += 1


def powers(k):
    """Return the three coefficients multiplied by 4k."""
    c = (2 * (k - 1) + 2) // 3
    return k * (k - 1), 4 * (k * k // 4), c * (c - 1 + 4 * (k - c))


def links():
    for k in range(2, 17):
        for order, c in product((1, 2, 3, 5, 19), range(k)):
            # beta, q, v are multiplied by 2k here.
            data = []
            for j in range(k):
                beta = j
                v = 2 * (c - k * (j < c))
                q = (order + 1) * v // 2
                delta = q - order * beta
                data.append((beta, q, delta))
                verify(max(delta, 0) <= max(v - beta, 0),
                       "ordinary end excess")
            for _ in range(9):
                end, interior = rng.randrange(50), rng.randrange(40)
                length = end + interior
                common = rng.randrange(end + 1)
                t = rng.randrange(max(0, common - 1), length + 1)
                drop = order * length + rng.randrange(5)
                for beta, q, delta in data:
                    ceiling = beta * (drop + interior) + common * delta
                    ceiling += (end - common) * max(0, delta)
                    verify(q * t <= ceiling + abs(q) * max(0, common - t),
                           "partial link with signed prefix and surplus drop")


def powers_and_ranges():
    scale = 12
    for k in range(2, 25):
        a, h, b = powers(k)
        verify(a <= h <= b and 3 * b <= 4 * k * k, "basic exponents")
        for omega in range(scale + 1):
            for d, rho in product(range(omega + 1), range(scale + 1)):
                eta, u = omega - d, min(omega, rho)
                v = max(u - d, 0)
                target = scale * a + u * (h - a) + v * (b - h)
                verify((scale - omega) * a + u * h <= target
                       <= scale * h + eta * (b - h), "terminal coefficient")
                for s in range(u + 1):
                    t = max(u - max(d, s), 0)
                    cost = (scale - s) * a + s * h + t * (b - a)
                    verify(cost <= target, "combined clearance and loss")
    for _ in range(50):
        # Increasing H discards chains in order. All chain weights are fixed.
        m = rng.randrange(2, 15)
        groups = list(range(0, 40 * m + 1, 40))
        chains = [(rng.randrange(40 * m), rng.randrange(500),
                   rng.randrange(2)) for _ in range(90)]
        totals = [[sum(w for h, w, end in chains if h >= stop and end == e)
                   for e in (0, 1)] for stop in groups]
        losses = [sum(row) - sum(nxt) for row, nxt in zip(totals, totals[1:])]
        j = min(range(m), key=losses.__getitem__)
        for h in range(groups[j], groups[j + 1] + 1):
            lost = sum(w for size, w, end in chains if groups[j] <= size < h)
            verify(m * lost <= sum(totals[0]), "fixed threshold family")


def coupled_grouping():
    for _ in range(1500):
        a = Q(rng.randrange(11, 1000), 11)
        d = Q(rng.randrange(13, 1500), 13)
        loss = Q(rng.randrange(1200), 7)
        sigma = rng.choice((Q(0), Q(1), Q(rng.randrange(201), 200)))
        multiplier = max(1, d / a)
        left = d**3 * (1 + min(loss, d) / (1 + sigma * d))
        right = (a * multiplier)**3 * (1 + min(loss, d) / (1 + sigma * a))
        verify(left <= right, "coupled effective grouping")


def moment_column(r, t):
    """Map a rational disk point w of radius r to z=(1+w)^2/(4w)."""
    c = (1 - t*t) / (1 + t*t)
    u, v = r*c, r*2*t / (1 + t*t)
    real = (2 + (r + 1/r) * c) / 4
    modulus = (1 + r*r + 2*u) / (4*r)
    weight = (1 + abs(real - Q(1, 2))) / (1 + modulus)**2
    return Q(1), u, v, u*u, u*v, v*v, weight


def null_vector(columns):
    rows = [list(row) for row in zip(*columns)]
    pivots = []
    for c in range(len(columns)):
        first = len(pivots)
        j = next((j for j in range(first, len(rows)) if rows[j][c]), None)
        if j is None:
            continue
        rows[j], rows[first] = rows[first], rows[j]
        pivot = [x / rows[first][c] for x in rows[first]]
        rows[first] = pivot
        for i, row in enumerate(rows):
            if i != first:
                rows[i] = [x - row[c] * y for x, y in zip(row, pivot)]
        pivots.append(c)
    free = next(c for c in range(len(columns)) if c not in pivots)
    ans = [Q(0)] * len(columns)
    ans[free] = Q(1)
    for row, c in zip(rows, pivots):
        ans[c] = -row[free]
    return ans


def moment_moves():
    for trial in range(28):
        cols = [moment_column(Q(rng.randrange(2, 9), 8),
                              Q(rng.randrange(1, 13), 7)) for _ in range(13)]
        wanted = 1 + trial % 12
        x = [Q(wanted, len(cols))] * len(cols)

        def totals():
            return [sum(u*v for u, v in zip(x, row)) for row in zip(*cols)]
        goal = totals()
        while True:
            active = [j for j, t in enumerate(x) if 0 < t < 1]
            if len(active) <= 7:
                break
            ids = active[:8]
            d = null_vector([cols[j] for j in ids])
            step = min(((1 - x[j]) / v if v > 0 else -x[j] / v)
                       for j, v in zip(ids, d) if v)
            for j, v in zip(ids, d):
                x[j] += step * v
            verify(totals() == goal and all(0 <= t <= 1 for t in x),
                   "seven-row null move")
        wanted_up = wanted - sum(int(t) for t in x)
        for i, j in enumerate(active):
            x[j] = Q(int(i < wanted_up))
        now = totals()
        verify(now[0] == wanted and abs(now[-1] - goal[-1]) <= 14,
               "integer degree and additive root weight")


def exact_complex_inputs():
    # For P=t(1-t)(t-1/2-ir)^N on [0,1] put u=t(1-t), L=1/4+r^2.
    # The squared modulus is u^2 (L-u)^N. Its maximum on [0,1/4]
    # occurs at min(1/4,2L/(N+2)). A group lacking one endpoint
    # marker attains all its individual maxima together at an endpoint.
    for r in (Q(0), Q(1, 2), Q(4, 7), Q(5), Q(10**6)):
        L = Q(1, 4) + r*r

        def paired(c):
            u = min(Q(1, 4), 2*L/(c+2))
            return u*u*(L-u)**c

        for N in range(13):
            n = N + 2
            whole = paired(N)
            individual = L**N / whole
            for k in range(2, n+1):
                sizes = [n//k + int(i < n%k) for i in range(k)]
                costs = []
                for a, b in product(range(k), repeat=2):
                    product_norm, remaining = Q(1), Q(1)
                    if a == b and sizes[a] < 2:
                        continue
                    for j, s in enumerate(sizes):
                        c = s - (j == a) - (j == b)
                        norm = paired(c) if a == b == j else L**c
                        product_norm *= norm
                        remaining *= L**c / norm
                    cost = product_norm / whole
                    verify(cost * remaining == individual and
                           1 <= cost <= individual,
                           "complex input loss and grouping identity")
                    costs.append(cost)
                optimum = min(costs)
                if r == Q(1, 2) and N == 4:
                    verify(individual == Q(27, 2)**2,
                           "six-root individual loss")
                    print("Six roots, width", k, "optimal squared ratio", optimum)


if __name__ == "__main__":
    links()
    powers_and_ranges()
    coupled_grouping()
    moment_moves()
    exact_complex_inputs()
    for label in sorted(counts):
        print(label, counts[label])
