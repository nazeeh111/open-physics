"""Independent checks of the three-site radius argument, no external imports.

Run with python3 -BSO hinge.py. Arbitrary-precision integers and fractions only.
"""

from collections import Counter
from fractions import Fraction as Q
from math import floor


def need(ok, *ctx):
    if not ok:
        raise ArithmeticError(*ctx)


def radius(k, r, s, rows):
    return max(max(abs(k * u - r), abs(k * v - s), abs(k * (u + v) - r - s)) for u, v in rows)


def cycles():
    total = edges = equal = reverse = 0
    for k in range(2, 53):
        for r in range(k):
            for s in range(r + 1):
                total += 1
                # Use the actual high indicator positions in each order.
                aligned = [(int(i < r), int(i < s)) for i in range(k)]
                cycle = [(int(i < r), int((i - r) % k < s)) for i in range(k)]
                diam = radius(k, r, s, aligned)
                need(radius(k, r, s, cycle) <= k - 1, k, r, s)
                if not s:
                    need(diam <= k - 1, k, r, s)
                    continue
                A, B = 7, 13
                a, b, U, V = (r, s, A, B) if r + s <= k else (k - s, k - r, B, A)
                need(0 < b <= a and a + b <= k and a - b == r - s, k, r, s)
                need(diam == 2 * k - a - b, k, r, s, diam)
                for cap in (k - 1, diam - Q(1, 2), diam, diam + Q(1, 2)):
                    need((diam > cap) == (a + b < 2 * k - cap), k, r, s, cap)
                    if diam > cap:
                        need(2 * b <= a + b < 2 * k - cap, k, r, s, cap)
                    edges += 1
                equal += a == b
                reverse += r + s > k
                z = Counter(A * (k * i - r) - B * (k * j - s) for i, j in cycle)
                expected = Counter()
                for price, count in (
                    ((k - a) * U + b * V, a),
                    (-a * U - (k - b) * V, b),
                    (-a * U + b * V, k - a - b),
                ):
                    expected[price] += count
                need(z == expected, k, r, s, z, expected)
                need(sum(t * w for t, w in z.items()) == 0, k, r, s)
    print(
        "cyclic residue triples",
        total,
        "radius contacts",
        edges,
        "equal positive residues",
        equal,
        "reversals",
        reverse,
    )


def grids():
    # After multiplying by k^2, a grid coefficient is r*(k-r+s).
    # If J/L <= 1/4096, every candidate surviving gL>Q satisfies
    # 4096*g > 4095*g'. Test that whole region, ignoring the radius
    # restriction by retaining the same sum throughout.
    total = survive = 0
    for k in range(2, 257):
        h = k * k // 4
        for p in range(2, k + 1):
            triples = [(r, p - r, r * (k - 2 * r + p)) for r in range((p + 1) // 2, p)]
            best = max(z for r, s, z in triples)
            for r, s, g in triples:
                total += 1
                t = r - s
                c = k - p
                need(8 * g == 4 * k * p + c * c - (2 * t - c) ** 2, k, r, s)
                if not t or g <= h or 4096 * g <= 4095 * best:
                    continue
                survive += 1
                need(50 * s >= k, k, r, s)
                if k < 32:
                    need(c <= 31 * t, k, r, s)
                else:
                    need(5 * p > 2 * k and 2 * (p - 2) > c, k, r, s)
                    # A grid point within 1/k of the unrestricted optimizer.
                    need(8 * best >= (k + p) ** 2 - 4, k, r, s)
                    # The squared inequality implies the stated weaker bound.
                    need(4096 * (2 * t - c) ** 2 <= 4 * 4096 + 8 * k * k, k, r, s)
    print("same-sum grids", total, "candidates surviving relaxed tests", survive)


def tilts():
    # Abstract rational data. Check the secant, both supporting lines,
    # and the bound on the gain at all changes of slope in theta.
    # Each row has the smallest F-Fx consistent with the available tests.
    rows = knots = tables = intersections = 0
    for k, r, s in [
        (3, 2, 1),
        (5, 3, 1),
        (5, 4, 3),
        (6, 5, 2),
        (7, 4, 2),
        (8, 5, 4),
        (10, 3, 1),
        (13, 12, 8),
        (31, 16, 1),
        (32, 17, 2),
        (65, 33, 32),
    ]:
        a, b = (Q(r, k), Q(s, k)) if r + s <= k else (Q(k - s, k), Q(k - r, k))
        t = a - b
        g = a * (1 - t)
        beta = b / (1 - t)
        rho = a / (1 - b)
        need(g - rho * b * t == b + (1 - a - b) * t / (1 - b), k, r, s)
        need(0 < beta <= Q(1, 2) and 0 < rho <= 1, k, r, s)
        for A, B in [(3210, 3210), (3209, 3216), (3217, 3209)]:
            U, V = (A, B) if r + s <= k else (B, A)
            plus = (1 - a) * U + b * V
            minus = a * U + (1 - b) * V
            mid = -a * U + b * V
            d = abs(A - B)
            w = min(A, B)
            L = max(A, B) + 17
            E = 53
            R = 17 + beta * d
            P = b * L - (1 - t) * R - E
            need(0 <= P <= b * w - E, k, r, s)
            need(max(a * plus, b * minus) <= g * (L - R), k, r, s)
            for u0, v0 in [(0, 2), (2, 0)]:
                mu = u0 + Q(r, k)
                nu = v0 + Q(s, k)
                need(beta * d * mu <= E and mu - nu - floor(mu - nu) == t, k, r, s)
                diffs = [
                    A * (u0 + int(i < r) - mu) - B * (v0 + int((i - r) % k < s) - nu)
                    for i in range(k)
                ]
                data = [
                    (u, v, A * (u - mu) - B * (v - nu), u - v - floor(mu - nu))
                    for u in range(9)
                    for v in range(9 - u)
                ]
                theta_set = {
                    0,
                    -minus,
                    plus,
                    mid,
                    t * P / (1 - b),
                    -t * P / b,
                    -w * 10,
                    w * 10,
                }
                for theta in theta_set:
                    knots += 1
                    gain = sum((max(0, z - theta) for z in diffs), Q(0)) / k
                    need(
                        gain == max(0, -theta, a * (plus - theta), b * minus - (1 - b) * theta),
                        k,
                        r,
                        s,
                    )
                    Hmin = max(0, -theta, t * P - (1 - b) * theta)
                    need(Hmin >= rho * t * P - a * theta, k, r, s, theta)
                    need(gain - Hmin <= max(0, g * (L - R) - rho * t * P), k, r, s, theta)
                    lower = lambda n, theta=theta, beta=beta, w=w, t=t, E=E: max(
                        0, beta * (w * (n - t) - theta) - E
                    )
                    p0, p1 = lower(0), lower(1)
                    for u, v, z, n in data:
                        extra = beta * d * v - E if B > A else 0
                        excess = max(0, theta - z, extra) + beta * (z - theta)
                        need(
                            excess >= lower(n) >= (1 - n) * p0 + n * p1,
                            k,
                            r,
                            s,
                            u,
                            v,
                            n,
                            theta,
                        )
                        rows += 1
                    need(
                        (1 - t) * p0 + t * p1 - (1 - beta) * theta >= t * P - (1 - b) * theta,
                        k,
                        r,
                        s,
                        theta,
                    )
                    intersections += int(theta in (t * P / (1 - b), -t * P / b))
                tables += 1
    print(
        "two-order tilt data",
        tables,
        "test prices",
        knots,
        "support intersections",
        intersections,
        "integer rows",
        rows,
    )


def site(phase, sign):
    # z=(1-w)/(1+w), phase w=R*(3+4i)/5 or real R.
    # Reflection swaps the endpoint ratio.
    real, imag = phase
    den = (1 + real) ** 2 + imag**2
    return sign * (1 - real**2 - imag**2) / den, -sign * 2 * imag / den


def solve(k, p, q, A, B, d):
    # d is the radius times k. The repeated site is zero and each
    # factor's exact norm is attained at one of the two endpoints.
    rows = [
        (i, j, max(0, A * i - B * j))
        for i in range(p + 1)
        for j in range(q + 1)
        if max(abs(k * i - p), abs(k * j - q), abs(k * (i + j) - p - q)) <= d
    ]
    prev = {(0, 0): 0}
    for _ in range(k):
        nxt = {}
        for (a, b), cost in prev.items():
            for i, j, val in rows:
                if a + i > p or b + j > q:
                    continue
                key = a + i, b + j
                new = cost + val
                if key not in nxt or nxt[key] > new:
                    nxt[key] = new
        prev = nxt
    return prev[(p, q)]


def exact_norms():
    local = 2**20
    count = 0
    best = 0
    for k, p, q in (
        (2, 1, 1),
        (3, 2, 1),
        (5, 8, 6),
        (5, 4, 7),
        (6, 11, 8),
        (7, 4, 2),
        (7, 9, 8),
    ):
        r, s = p % k, q % k
        need(0 < s <= r, k, p, q)
        contact = max(r + s, 2 * k - r - s)
        for A, B in ((7, 7), (10, 6), (5, 11)):
            for real, imag in [(Q(1), Q(0)), (Q(3, 5), Q(4, 5))]:
                z1 = site((real * 2**A, imag * 2**A), 1)
                z2 = site((real * 2**B, imag * 2**B), -1)
                for z, price, sign in ((z1, A, 1), (z2, B, -1)):
                    x, y = z
                    d1 = (sign - x) ** 2 + y * y
                    d2 = (sign + x) ** 2 + y * y
                    need(d1 == d2 * 4**price and d2 * 4096**2 >= 1, x, y)
                # At distance y from either endpoint on its half,
                # log gains of the two minority factors together are
                # at most 4096*(p+q)*y. Background log drops by at
                # least (local-p-q)*y in every degree-local row.
                need(local - p - q > 4096 * (p + q))
                count += 1
            optimum = solve(k, p, q, A, B, k * (p + q))
            mean = Q(A * p - B * q, k)
            H = Q(optimum, k)
            need(H >= max(0, mean))
            cyclic = [(p // k + int(i < r), q // k + int((i - r) % k < s)) for i in range(k)]
            upper = sum(max(A * u - B * v, 0) for u, v in cyclic)
            centered = [A * u - B * v - mean for u, v in cyclic]
            theta = -mean
            hinge = sum((max(0, z - theta) for z in centered), Q(0)) / k - H
            need(k * hinge == upper - optimum)
            costs = [solve(k, p, q, A, B, D) for D in (k - 1, Q(2 * contact - 1, 2), contact)]
            need(optimum <= costs[2] <= costs[1] <= costs[0] <= upper, k, r, s, A, B, costs)
            best = max(best, costs[0] - optimum)
    print(
        "actual rational real and complex inputs",
        count,
        "largest exact restricted log loss in bits",
        best,
    )


if __name__ == "__main__":
    cycles()
    grids()
    exact_norms()
    tilts()
