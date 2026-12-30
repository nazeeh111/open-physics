"""Exact arithmetic checks for flips, strip searches and stopping rules.

Run with python3 -BSO walk.py. Genuine norms use complex rational
sites within the central vertical strip. The squared norm is the larger
endpoint product because each individual distance on either half-interval
is largest at that endpoint. A second suite uses convex integer heights.
"""

from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from math import prod
from random import Random


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def strips():
    count = excluded = pieces = 0
    for K in range(3, 16):
        for d in range(1, K - 1):
            h = K - d
            for b, left, right in product(range(1, h), range(5), range(1, 6)):
                # z = d*t. Generate the two event lists directly and merge.
                end = min(d * right, b + h * left)
                V = {d * m for m in range(1, right + 1) if d * m <= end}
                U = {b + h * j for j in range(left + 1) if b + h * j <= end}
                if U & V:
                    excluded += 1
                    continue
                events = sorted({0} | V | U)
                M = min((K * right - b - 1) // h, (b + K * left) // d)
                check(len(events) == M + 2, events, K, d, b, left, right)
                for r, (s, t) in enumerate(zip(events, events[1:])):
                    m, w = divmod(b + h * r, K)
                    j = m - r
                    check(m == (s + t) // (2 * d) and j == (2 * b - s - t) // (2 * h))
                    check(0 < w < K and w != d and (w > d) == (t in V))
                    check(r * d * h < t * K < (r + 2) * d * h)
                    pieces += 1
                count += 1
    print(
        "Exact merged strips",
        count,
        "pieces",
        pieces,
        "simultaneous-event exclusions",
        excluded,
    )


def grids():
    # All possible negative run lengths in the indicated finite ranges.
    nchecks = 0
    for power in range(1, 9):
        N = 2**power
        for length in range(N + 1, 4000):
            end = length - 1
            scale = 1 << ((end // N).bit_length() - 1)
            r = (end // scale) * scale
            check(0 <= end - r and N * (end - r) <= end)
            check(N * (length + 1 - r) <= 2 * (length + 1))
            nchecks += 1
    for den in (16, 17, 27, 63, 64, 65, 512, 4096):
        g = den // 4
        for length in range(25, 20000, 7):
            b = 24
            while b * g < length:
                b *= g
            check(b < length <= b * g and b * den >= 2 * (length + 1))
            nchecks += 1
    print("Exact progression and truncation tests", nchecks)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def bary(tri, z, k):
    A, B, C = tri
    P, Q = sub(B, A), sub(C, A)
    orient = det(P, Q)
    check(abs(orient) == 1, tri)
    p = sub(z, tuple(k * a for a in A))
    m, n = det(p, Q) * orient, det(P, p) * orient
    return {A: k - m - n, B: m, C: n}


def central(sites, D):
    def values(sign):
        return tuple((D * sign - a) ** 2 + b**2 if a is not None else D**2 for a, b in sites)

    ends = values(-1), values(1)
    check(all(a is None or 2 * abs(a) <= D for a, b in sites))
    return lambda u: max(prod(v**c for v, c in zip(e, u)) for e in ends)


def projection_check(path, last, z, k, st):
    # Conditional flux from the post-second triangle through actual flips.
    (_, X2, Z2, _, _) = path[1]
    Y2 = path[1][0]
    P, Q = sub(X2, Y2), sub(Z2, Y2)
    W = sub(path[-1][3], path[-1][0])
    a, b = abs(det(W, Q)), abs(det(P, W))
    check(a and b and a + b >= len(path), a, b, W, path)
    start = path[1][4]
    initial = bary(start, z, k)
    for J in range(3):
        if not (P[J] and Q[J]):
            continue
        atoms = {u: {u: Fr(w)} for u, w in initial.items() if w}
        for Y, X, Z, V, nxt in path[2:]:
            wt = bary((Y, X, Z), z, k)
            e = min(wt[X], wt[Z])
            for f in atoms.values():
                for middle in X, Z:
                    if not e or not f.get(middle):
                        continue
                    moved = f[middle] * e / wt[middle]
                    ratio = Fr(middle[J] - Y[J], V[J] - Y[J])
                    check(0 <= ratio <= 1)
                    f[middle] -= moved
                    f[Y] = f.get(Y, 0) + (1 - ratio) * moved
                    f[V] = f.get(V, 0) + ratio * moved
            for row, w in bary(nxt, z, k).items():
                check(sum(f.get(row, 0) for f in atoms.values()) == w)
        i = (J + 1) % 3
        xi = {}
        for u, f in atoms.items():
            check(all(not mass or v in last for v, mass in f.items()))
            check(sum(f.values()) == initial[u])
            check(sum(mass * (v[J] - u[J]) for v, mass in f.items()) == 0)
            xi[u] = sum(mass * (v[i] - u[i]) for v, mass in f.items()) / initial[u]
        width = max(xi.values()) - min(xi.values())
        check(width <= Fr(max(a, b) + 1, abs(W[J])) <= 1, xi)
        check(sum(initial[u] * v for u, v in xi.items()) == 0)
        positive = sum(initial[u] * max(0, v) for u, v in xi.items()) / k
        check(positive <= Fr((k // 2) * (k - k // 2), k * k) * width)
        st["couplings"] += 1


def instance(q, k, z, lo, hi, score, genuine, st):
    @lru_cache(None)
    def value(u):
        return score(u)

    def total(weights):
        if genuine:
            return prod(value(u) ** t for u, t in weights.items())
        return sum(t * value(u) for u, t in weights.items())

    def pair(a, b):
        return value(a) * value(b) if genuine else value(a) + value(b)

    def inside(u):
        return all(a <= x <= b for x, a, b in zip(u, lo, hi))

    def row(x, y):
        return x, y, q - x - y

    check(sum(z) == k * q and all(k * a < x < k * b for a, x, b in zip(lo, z, hi)))
    D = 10 * k * (q + 1)
    K = k * D**2
    pert = add(tuple(x * D**2 for x in z), (k * D, k, -k * (D + 1)))
    x, y = pert[0] // K, pert[1] // K
    tri = (
        row(x, y) if (x + y + 1) * K > pert[0] + pert[1] else row(x + 1, y + 1),
        row(x + 1, y),
        row(x, y + 1),
    )
    path = []
    while True:
        ws, wt = bary(tri, pert, K), bary(tri, z, k)
        check(min(ws.values()) > 0 and min(wt.values()) >= 0 and all(map(inside, tri)))
        errors = []
        for Y in tri:
            X, Z = (u for u in tri if u != Y)
            V = sub(add(X, Z), Y)
            if inside(V) and pair(Y, V) < pair(X, Z):
                errors.append((Y, X, Z, V))
        if not errors:
            break
        check(len(errors) == 1)
        Y, X, Z, V = errors[0]
        P, Q = sub(X, Y), sub(Z, Y)
        check(all(a * b >= 0 for a, b in zip(P, Q)), tri)
        check(ws[X] != ws[Z])
        nxt = (Y, V, X if ws[X] > ws[Z] else Z)
        e = min(wt[X], wt[Z])
        st["zero moves"] += int(not e)
        wnew = bary(nxt, z, k)
        check(wnew[V] == e and wnew[Y] == wt[Y] + e)
        if k <= 100:
            check(total(wnew) <= total(wt))
        path.append((Y, X, Z, V, nxt))
        tri = nxt
        check(len(path) <= 3 * q)
    if len(path) >= 2:
        projection_check(path, tri, z, k, st)

    # Reconstruct all batches independently of how many flips got recorded.
    p = 0
    phases = []
    while p < len(path):
        Y, X, Z, _, _ = path[p]

        def length(u, Y=Y):
            return sum(t * t for t in sub(u, Y)[:2])

        if length(X) < length(Z):
            X, Z = Z, X
        S = sub(Z, Y)

        def U(j, Y=Y, S=S):
            return add(Y, tuple(j * v for v in S))

        def V(m, X=X, S=S):
            return add(X, tuple(m * v for v in S))

        left = right = 0
        while inside(U(-left - 1)):
            left += 1
        while inside(V(right + 1)):
            right += 1
        ws = bary((Y, X, Z), pert, K)
        b, d = ws[Z], ws[X]
        h = K - d
        M = min((K * right - b - 1) // h, (b + K * left) // d)
        check(0 <= M < 2 * q)
        R = 0
        for idx in range(M + 1):
            m, w = divmod(b + h * idx, K)
            j = m - idx
            check(0 < w < K and w != d)
            if pair(V(m + 1), U(j)) < pair(V(m), U(j + 1)):
                check(idx == R, "negative piece after stop")
                predicted = {V(m + 1), U(j), U(j + 1) if w > d else V(m)}
                check(predicted == set(path[p + R][4]), predicted, path[p + R])
                R += 1
        check(R >= 1)
        p += R
        phases.append(R)
    check(prod(phases) <= 2 * q * q)
    if q <= 14:
        rows = [row(x, y) for x in range(q + 1) for y in range(q - x + 1) if inside(row(x, y))]
        for v in rows:
            coeff = bary(tri, v, 1)
            rhs = {w: a for w, a in coeff.items() if a > 0}
            lhs = {w: -a for w, a in coeff.items() if a < 0}
            lhs[v] = lhs.get(v, 0) + 1
            check(total(lhs) >= total(rhs), v, tri)
            st["supports"] += 1
        if k <= 4 and q <= 6:

            @lru_cache(None)
            def best(t, remaining):
                if t == 1:
                    return value(remaining) if inside(remaining) else None
                costs = []
                for u in rows:
                    rest = sub(remaining, u)
                    if any(x < 0 or x > (t - 1) * q for x in rest):
                        continue
                    v = best(t - 1, rest)
                    if v is not None:
                        costs.append(v * value(u) if genuine else v + value(u))
                return min(costs, default=None)

            check(best(k, z) == total(wt))
            st["DP"] += 1
    st["norm" if genuine else "convex"] += 1
    st["flips"] += len(path)
    st["max flips"] = max(st["max flips"], len(path))
    st["max phases"] = max(st["max phases"], len(phases))
    st["max batch"] = max(st["max batch"], max(phases, default=0))


def geometry():
    rng = Random(161803)
    st = Counter()
    for nv in range(700):
        q = rng.randint(2, 14)
        k = rng.choice([2, 3, 4, 5, 6, 7, 9, 31, 10**8 + 7])
        while True:
            a, b = sorted(rng.sample(range(1, k * q), 2))
            z = a, b - a, k * q - b
            if max(z) < k * q:
                break
        lo = tuple(rng.randrange((v - 1) // k + 1) if nv % 3 else 0 for v in z)
        hi = tuple(rng.randint(v // k + 1, q) if nv % 3 else q for v in z)
        sites = [(rng.randint(-16, 16), rng.randint(-32, 32)) for _ in range(3)]
        if nv % 10 == 0:
            sites[-1] = (None, None)
        instance(q, k, z, lo, hi, central(sites, 32), True, st)
        slopes = [(rng.randint(-12, 12), rng.randint(-12, 12)) for _ in range(2)]

        def height(v, k=k, z=z, slopes=slopes):
            return max(abs(c * (k * v[0] - z[0]) + d * (k * v[1] - z[1])) for c, d in slopes)

        instance(q, k, z, lo, hi, height, False, st)
    for q in (32, 63, 64, 127, 128):
        for k in (2, 3, 7, 10**8 + 7):
            r = k // 2
            m = k - r
            z = (r * (q - 1) + m, m * (q - 1), r)
            sites = [(-1, 0), (3, 0), (-2 * q, 0)]
            instance(q, k, z, (0,) * 3, (q,) * 3, central(sites, 4 * q), True, st)
    check(st["couplings"] and st["DP"] and st["zero moves"] and st["max batch"] >= 30)
    print("Exact finite checks", dict(st))


if __name__ == "__main__":
    strips()
    grids()
    geometry()
