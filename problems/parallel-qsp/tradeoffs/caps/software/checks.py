"""Exact arithmetic checks for the capped factorization manuscript.

Run python3 -B checks.py. Uses only the standard library and examples.T.
These tests verify finite choices and identities. The existence of uniform
constants and the location of the peaks use the analytical proof.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, floor, gcd, isqrt
from random import Random

from examples import T

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks")

J = 100000
stats = Counter()
counts = Counter()
packet_stats = Counter()


def price(xs):
    return sum(max(x, 0) for x in xs)


def height(q):
    r = floor((1 / q + 1) / 2)
    return r * (1 - r * q)


def error(m, w, b):
    assert sum(b) == m and all(type(z) is int and m * z >= 0 for z in b)
    return [m * x - u for x, u in zip(w, b, strict=True)]


def balanced(m, k):
    f, r = divmod(m, k)
    return [f + int(j < r) for j in range(k)]


def top(xs):
    b = [floor(x) for x in xs]
    n = sum(xs) - sum(b)
    assert n == int(n) and 0 <= n < len(xs)
    for j in sorted(range(len(xs)), key=lambda j: b[j] - xs[j])[: int(n)]:
        b[j] += 1
    return b


def unit(N, k, q):
    b = balanced(N, k)
    r = N % k
    if r == 0:
        return [F(1, k)] * k, b
    D = min(height(q), F(r * (k - r), k))
    eps = [-D / r] * r + [D / (k - r)] * (k - r)
    w = [(u + e) / N for u, e in zip(b, eps)]
    assert sum(w) == 1 and 0 < min(w) <= max(w) <= q
    assert k == 2 or min(w) >= F(2, 3 * k)
    assert error(N, w, b) == eps
    return w, b


def simultaneous(m, n, k, q):
    """Integer rows for nonnegative masses with a common share and nesting."""
    assert k >= 3 and F(1, k) <= q <= F(1, k - 1)

    def check(label, w, b, c):
        stats["nested " + label] += 1
        assert sum(w) == 1 and min(w) >= F(1, (2 if k >= 5 else 8) * k) and max(w) <= q
        assert min(b + c) >= 0
        for mass, row in [(m, b), (n, c)]:
            v = error(mass, w, row)
            assert max(map(abs, v)) <= 1 and price(v) <= height(q)
        assert all((x - y) * (m - n) >= 0 for x, y in zip(b, c))
        assert m != n or b == c
        return w, b, c

    if m == 0 or n == 0 or m == n:
        w, b = unit(max(m, n), k, q)
        return check("single", w, b if m else [0] * k, b if n else [0] * k)
    if q == F(1, k):
        return check("balanced", [q] * k, balanced(m, k), balanced(n, k))
    xm, x = F(m % k, k * m), F(n % k, k * n)
    if xm < x:
        w, b, c = simultaneous(n, m, k, q)
        return w, c, b
    delta = q - F(1, k)
    X = (k - 1) * delta
    # Handle both masses below k first, including a = k-1 exactly.
    if x == F(1, k):
        w = [q] * (k - 2) + [(1 - (k - 2) * q) / 2] * 2
        return check("small", w, balanced(m, k), balanced(n, k))
    if x > X:
        w = [q] * (k - 1) + [F(1, k) - X]
        return check("cap", w, balanced(m, k), balanced(n, k))
    r = m % k
    if not r:
        return check("divisible", [F(1, k)] * k, balanced(m, k), balanced(n, k))
    if r == k - 1:
        e = max(F(0), F(r * (k - r), k) - height(q))
        if not x and e:
            shift = e / m
            w = [F(1, k) + shift / (k - 2)] * (k - 2) + [F(1, k), F(1, k) - shift]
            return check("zero grid", w, balanced(m, k), top([n * y for y in w]))
        label = "one floor"
        if x < e / m:
            label = "step grid"
            x += F(ceil(n * (e / m - x)), n)
            assert x <= min(xm, X)
        g = x
        w = [F(1, k) + g / r] * r
    else:
        e = max(F(0), F(r * (k - r), k) - height(q))
        g = min(r * delta, max(x, e / m))
        label = "decreased" if g > x else "increased" if g < x else "unchanged"
        w = [F(1, k) + g / r] * r + [F(1, k) + (x - g) / (k - r - 1)] * (k - r - 1)
    w.append(F(1, k) - x)
    return check(label, w, balanced(m, k), top([n * y for y in w]))


def lift_prices(k, q, mw, mA, mB, r, p, err):
    assert 1 <= r <= J and gcd(r, p) == 1 and abs(r * err) <= F(1, J)
    ratio = F(p, r) + err
    N = r * (mw + mA) + p * mB
    w, b, a = simultaneous(abs(N), mA, k, q)
    if N < 0:
        b = [-v for v in b]
    e = error(N, w, b)
    targets = [mB * u for u in w]
    if r > 1:
        ip = pow(p, -1, r)
        residues = [(ip * t) % r for t in b]
        pieces = top([(t - g) / r for t, g in zip(targets, residues)])
        B = [j * r + g for j, g in zip(pieces, residues)]
        stats["joint progression"] += 1
    else:
        B = top(targets)
        if price(e) > height(q) / 2 and err:
            n = ceil(F(k, 24))
            positives = [j for j, x in enumerate(e) if x >= F(1, 24)]
            negatives = [j for j, x in enumerate(e) if x <= F(-1, 24)]
            assert min(len(positives), len(negatives)) >= n
            for i, j in zip(positives[:n], negatives[:n]):
                step = 24 if err > 0 else -24
                B[i] += step
                B[j] -= step
            stats["joint signed pairs"] += 1
        else:
            stats["joint slack"] += 1
    assert all((x - p * y) % r == 0 for x, y in zip(b, B))
    Z = [(x - p * y) // r for x, y in zip(b, B)]
    W = [z - y for z, y in zip(Z, a)]
    vb = error(mB, w, B)
    va = error(mA, w, a)
    vz = error(mw + mA, w, Z)
    vw = error(mw, w, W)
    assert min(W + B + a) >= 0 and max(map(abs, vb)) <= max(25, r)
    assert all(x == u + v for x, u, v in zip(vz, vw, va))
    assert price(x + ratio * y for x, y in zip(vz, vb)) <= height(q)
    assert price(va) <= height(q)
    assert max(map(abs, vw)) <= 2 + 25 * abs(p)
    return w, W, a, B


def merge_packets(masses, coeffs, eps):
    s = len(masses)
    rows = [
        (n, b, tuple(int(i == j) for j in range(s)))
        for i, (n, b) in enumerate(zip(masses, coeffs))
        if n
    ]
    steps = 0
    while True:
        chosen = max(
            (r for r in rows if abs(r[1]) >= eps), key=lambda r: abs(r[1]), default=None
        )
        if not chosen:
            break
        n, x, a = chosen
        other = next((r for r in rows if r[1] * x < 0 and abs(r[1]) >= eps), None)
        if not other:
            break
        m, y, b = other
        j = min(m, n)
        rows.remove(chosen)
        rows.remove(other)
        if n - j:
            rows.insert(0, (n - j, x, a))
        if m - j:
            rows.append((m - j, y, b))
        rows.append((j, x + y, tuple(i + l for i, l in zip(a, b))))
        steps += 1
        assert steps <= s * s * (ceil(1 / eps) + 1)
        assert abs(x + y) <= abs(x) - eps and len(rows) <= s
    assert tuple(sum(n * v[i] for n, _, v in rows) for i in range(s)) == tuple(masses)
    assert all(sum(x * y for x, y in zip(b, coeffs)) == w for _, w, b in rows)
    flip = -1 if any(y <= -eps for _, y, _ in rows) else 1
    large = [(n, x * flip, v) for n, x, v in rows if abs(x) >= eps]
    tiny = [(n, x * flip, v) for n, x, v in rows if abs(x) < eps]
    assert all(eps <= x <= 1 for _, x, _ in large)
    return large, tiny, steps, flip


def scalar(masses, coeffs, k, Q, stats):
    c = F(1, 16)
    s = len(masses)
    eps = c * c / (16 * s)
    h = height(Q)
    assert h >= k * c and k * Q >= 1 and max(map(abs, coeffs)) <= 1
    large, tiny, steps, flip = merge_packets(masses, coeffs, eps)
    stats["most merge steps"] = max(stats["most merge steps"], steps)
    stats["longest packet"] = max([stats["longest packet"]] + [sum(r[2]) for r in large + tiny])
    bases = [[0] * k for _ in masses]

    def unpack(row, contents):
        for i, m in enumerate(contents):
            if m:
                for j, y in enumerate(row):
                    bases[i][j] += m * y

    P = [F(0)] * k
    assigned = []
    for n, b, contents in large:
        t, r = divmod(n, k)
        row = [t] * k
        for j in sorted(range(k), key=P.__getitem__)[:r]:
            row[j] += 1
        P = [x + b * y for x, y in zip(P, row)]
        unpack(row, contents)
        assigned.append((n, row))
    assert max(P) - min(P) <= 1
    V = sum(P)
    D = price(x - V * Q for x in P)
    good = set()
    if not V:
        w = [F(1, k)] * k
        stats["no large types"] += 1
    elif D <= h / 2:
        l = max(c / (8 * k), F(1, k) - 1 / V)
        r = min(Q, F(1, k) + 1 / V)
        w = [max(l, min(r, x / V)) for x in P]
        missing = 1 - sum(w)
        for j, x in enumerate(w):
            change = max(l - x, min(r - x, missing))
            w[j] += change
            missing -= change
        assert not missing
        assert price(V * x - y for x, y in zip(w, P)) <= h / 2
        stats["ordinary clip"] += 1
    else:
        G = [j for j, y in enumerate(P) if y > V * Q]
        p = min(P)
        assert 1 <= len(G) < 1 / Q
        A = sum(p + 1 - P[j] for j in G)
        B = sum(y - p for j, y in enumerate(P) if j not in G)
        assert A + B <= 2 * (h - D) / c
        e = [min(V * Q - y, c / 4) for y in P]
        assert sum(e) <= 0
        missing = -sum(e)
        for j, y in enumerate(P):
            change = min(V * Q - y - e[j], missing)
            e[j] += change
            missing -= change
        assert not missing and price(e) == D
        assert sum(abs(x) < c / 4 for x in e) <= 8 * (h - D) / c**2
        good = {j for j, x in enumerate(e) if x >= c / 4}
        w = [(x + y) / V for x, y in zip(e, P)]
        stats["large clip"] += 1
        stats["equality"] += int(D == h)
        stats["small positive"] += int(any(0 < x < c / 4 for x in e))
        stats["small negative"] += int(any(-c / 4 < x < 0 for x in e))
    assert sum(w) == 1 and c / (8 * k) <= min(w) <= max(w) <= Q
    for n, row in assigned:
        assert max(map(abs, error(n, w, row))) <= 1 + 2 / eps
    for n, b, contents in tiny:
        row = [floor(n * x) for x in w]
        choices = [j for j, x in enumerate(w) if n * x != row[j]]
        for j in sorted(choices, key=lambda j: b * (j in good), reverse=True)[: n - sum(row)]:
            row[j] += 1
        v = error(n, w, row)
        assert sum(b * v[j] for j in good) <= 0
        unpack(row, contents)
    E = [error(n, w, row) for n, row in zip(masses, bases)]
    assert all(abs(x) <= s * stats["longest packet"] * (1 + 2 / eps) for v in E for x in v)
    assert price(flip * sum(x * y for x, y in zip(coeffs, col)) for col in zip(*E)) <= h
    stats["assignments"] += 1
    return w, bases


def scalar_trials():
    stats = Counter()
    rng = Random(127)
    for k in (2, 3, 4, 5, 8, 17, 31, 64):
        for q in (F(1, k), F(2, 2 * k - 1), min(F(7, 8), F(1, k - 1)), F(10**7, k * 10**7 - 1)):
            scalar(
                [k // 2, 10**20 + 1, 10**20 - 1], [F(1), F(1, 50000), F(-1, 50001)], k, q, stats
            )
            scalar([k, k, k], [F(-1), F(1), F(-1, 50001)], k, q, stats)
            for _ in range(14):
                s = rng.randint(1, 6)
                masses = [
                    rng.choice((0, 1, k // 2, k - 1, k + 1, 10**18 + rng.randrange(1, 80)))
                    for _ in range(s)
                ]
                coeffs = [
                    rng.choice(
                        (
                            F(1),
                            F(-1),
                            F(rng.randint(-1000, 1000), 1000),
                            F(1, 10**6),
                            F(-1, 10**6),
                            F(1, 3),
                        )
                    )
                    for _ in range(s)
                ]
                scalar(masses, coeffs, k, q, stats)
    for sign in (-1, 1):
        scalar([3, 1, 511], [F(1), F(3, 7) + F(sign, 100000), F(1, 50000)], 8, F(1, 8), stats)
    scalar([1, 1000000, 1], [F(1), -F(1, 4096 * 3), F(0)], 5, F(2, 9), stats)
    assert all(
        stats[x] for x in ("small positive", "small negative", "equality", "no large types")
    )
    print("Scalar projection", dict(stats))


def combine(*terms):
    return [sum(c * row[j] for c, row in terms) for j in range(len(terms[0][1]))]


def triangle(x, y):
    return max(abs(x), abs(y), abs(x + y))


def F_two(d):
    assert F(1, 8) <= d <= F(1, 2)
    return max(d, *(p * d / (1 + p * p * d) for p in (2, 3)))


def two_row(N, A, d, c, H):
    """Exact independent interval search for the two-slot joint lemma."""
    R = (c + H) * F_two(d)
    for i, j in product(range(abs(N) + 1), range(A + 1)):
        if N >= 0 and (
            N <= A and (i > j or N - i > A - j) or A <= N and (j > i or A - j > N - i)
        ):
            continue
        b = -i if N < 0 else i
        lo, hi = d, 1 - d
        for slope, intercept, bound in [
            (N, b, 4),
            (A, j, 4),
            (c * N, c * b, R),
            (H * A, H * j, R),
            (c * N + H * A, c * b + H * j, R),
        ]:
            if slope < 0:
                slope, intercept = -slope, -intercept
            if slope:
                lo = max(lo, F(intercept - bound, slope))
                hi = min(hi, F(intercept + bound, slope))
            elif abs(intercept) > bound:
                lo, hi = 1, 0
        if lo <= hi:
            assert triangle(c * (N * lo - b), H * (A * lo - j)) <= R
            return lo, b, j
    raise AssertionError((N, A, d, c, H))


def denominators():
    for d in [F(1, 8), F(1, 6), F(1, 5), F(1, 4), F(1, 3), F(1, 2)]:
        for r, N, A in product((1, 2, 13), range(-6, 7), (0, 1, 3, 5)):
            c = F(8, 17)
            H = 1 - c
            x, b, a = two_row(N, A, d, c / r, H)
            # p=-1, N=r Z-m_B, where Z=m_w+A.
            Z = 2 * 10**8 + A + 7
            mB = r * Z - N
            for s in (-1, 1):
                ratio = -F(1, r) + F(s, r * 10**5)
                start = (mB * x + b) / r
                choices = [r * i - b for i in {floor(start), ceil(start)}]
                feasible = False
                for B in choices:
                    assert (b + B) % r == 0 and 0 <= B <= mB
                    W = (b + B) // r - a
                    assert 0 <= W <= Z - A
                    vB = mB * x - B
                    vZ = Z * x - W - a
                    vA = A * x - a
                    if triangle(c * (vZ + ratio * vB), H * vA) <= F_two(d):
                        assert abs(vB) <= r
                        feasible = True
                assert feasible
                counts["two-slot denominator " + str(r)] += 1
    # Some choices fit the joint triangle without fitting the sum bound.
    d = F(1, 8)
    c = F(8, 17)
    x = -3 * d * c
    y = d * (1 - c)
    assert triangle(x, y) == F_two(d) < abs(x) + abs(y)
    # With different weights the sum bound fails at every admissible share.
    # On [d,1/2] the expression is linear between these four breakpoints.
    c = F(5, 14)
    cuts = (d, F(1, 6), F(1, 3), F(1, 2))

    def dist(z):
        return min(z - floor(z), ceil(z) - z)

    assert min(c * dist(3 * x) + (1 - c) * x for x in cuts) == F(3, 14) > F_two(d)
    assert triangle(-3 * d * c, d * (1 - c)) == F(15, 112) < F_two(d)


def permute_small(k, ma, mb, w, c, H, S, bA, bB):
    M = 1 + F(w, k)
    q = 1 / (k - k / (8 * M))
    h = height(q)
    n = w + ma + mb
    u = [F(1, k)] * k
    A, B = balanced(ma, k), balanced(mb, k)
    a, b = error(ma, u, A), error(mb, u, B)
    left = combine((S + bA, a), (S, b))
    right = combine((S, a), (S + bB, b))
    p = list(map(max, left, right))
    assert sum(p) == price(combine((bA, a), (-bB, b))) <= height(F(1, k)) * H
    scores = sorted(range(k), key=p.__getitem__, reverse=True)
    shares, U = unit(n, k, q)
    u = [shares[scores.index(j)] for j in range(k)]
    N = [U[scores.index(j)] for j in range(k)]
    en = error(n, u, N)
    assert min(x - y - z for x, y, z in zip(N, A, B)) >= 0
    if price(en) >= h / 2:
        assert min(map(abs, en)) >= h / (2 * k)
        assert sum(p[j] for j in range(k) if en[j] < 0) >= 0
        assert all((c * x + y) * x > 0 for x, y in zip(en, p))
        counts["permutation active"] += 1
        counts["negative residuals"] += int(min(p) < 0)
    else:
        counts["permutation slack"] += 1
    assert price(combine((c, en), (1, p))) <= h * c + height(F(1, k)) * H
    assert max(abs(x - y) for x, y in zip(a, error(ma, u, A))) <= F(ma, n)
    assert max(abs(x - y) for x, y in zip(b, error(mb, u, B))) <= F(mb, n)


def aggregate(k, ma, mb, w, c, H, S, bA, bB, gA, gB, gQ, regime):
    M = 1 + F(w, k)
    if regime == "large":
        q = F(2, 2 * k - 1)
        qp = q - 4 / (k * M)
        assert qp > F(1, k)
    else:
        g = F(0) if regime == "balanced" else k / (8 * M)
        qp = q = 1 / (k - g)
        assert g * M / k <= 1 and c <= 2 * H
    assert (height(qp) - height(q)) * M <= 4 * k
    if min(bA, bB) <= H / 2:
        swap = bB < bA
    else:
        swap = gA < gB
    if swap:
        ma, mb = mb, ma
        bA, bB = bB, bA
        gA, gB = gB, gA
    chi = (gB - gQ) / (gA - gQ)
    assert 0 < chi and chi * bA <= H and bA <= 2 * bB
    u, (A, B) = scalar([ma, mb], [-chi * bA / H, bB / H], k, qp, packet_stats)
    a, b = error(ma, u, A), error(mb, u, B)
    proj = combine((bB, b), (-chi * bA, a))
    assert price(proj) <= height(qp) * H
    lam = combine((-(c + S + bA) / (gA - gQ), a), (-(c + S) / (gA - gQ), b))
    R = combine((1, lam), (1, a), (1, b))
    n = w + ma + mb
    U = top([n * x - r for x, r in zip(u, R)])
    if regime == "large":
        s = [(v + r) / n for v, r in zip(U, R)]
    else:
        s = u
    eps = combine((1, error(n, s, U)), (-1, R))
    assert sum(eps) == 0 and max(map(abs, eps)) <= 1
    assert max(eps) - min(eps) <= 1
    assert price(eps) <= height(F(1, k))
    if regime != "large":
        assert c * (price(eps) - height(q)) <= 2 * k * H / M
        counts["nonzero rounding reserve"] += int(any(eps))
    W = [i - j - l for i, j, l in zip(U, A, B)]
    assert min(s) > 0 and max(s) <= q and sum(s) == 1
    assert min(W) >= 0 and max(abs(x - y) for x, y in zip(u, s)) <= 2 / (k * M)
    dw, da, db = error(w, s, W), error(ma, s, A), error(mb, s, B)
    ea, eb = combine((1, da), (-1, a)), combine((1, db), (-1, b))
    assert dw == combine((1, lam), (-1, ea), (-1, eb), (1, eps))
    assert error(n, s, U) == combine((1, R), (1, eps))
    for g, l1, l2 in [(gA, S + bA, S), (gB, S, S + bB)]:
        true = combine((g, dw), (c + l1, da), (c + l2, db), (-gQ, lam))
        corr = combine((c + l1 - g, ea), (c + l2 - g, eb))
        orig = combine((g - gQ, lam), (c + l1, a), (c + l2, b))
        assert true == combine((1, corr), (1, orig), (g, eps))
        assert all(g * x <= c * max(x, 0) + 1 for x in eps)
        if g == gA:
            assert all(x == 0 for x in orig)
        else:
            assert orig == combine(
                (1, proj), ((1 - chi) * (c + S), a), ((1 - chi) * (c + S), b)
            )
    counts[regime + " aggregate"] += 1


def progression():
    """Check (cf:congruence) at the lower share and at a second trial.

    n=2^R, delta=p^-2, p a power of two. Use the rational interior
    d=delta*(1+1/R). Since log(n/2)<R, this leaves a slightly smaller
    margin than the proof. The count and cost comparisons are exact.
    """
    tests = 0
    for p in (4, 8, 16, 32, 64, 128, 256, 512):
        R = 2 * max(1400, p * p.bit_length())
        n = 2**R
        delta = F(1, p * p)
        q = int((1 - delta) * n)
        d = delta * (1 + F(1, R))
        t = T(d)
        c = 1 / (1 + p * p * d)
        assert c * p * d == t and T(delta) == F(1, 2 * p)
        assert 0 <= R * (t - T(delta)) <= T(delta)
        H = (R // 2) ** 3
        for mu, nu in [(1, 1), (1, H), (H, 1), (H, H - 1), (H - 1, H)]:
            N = -p - mu
            mw = (isqrt(n) - 1) // nu * nu + (N * pow(mu, -1, nu)) % nu - nu
            mB = (mu * mw - N) // nu
            m0 = n - mw - mB - 1
            assert mu * mw - nu * mB == N and min(mw, mB) > R**40 and m0 > max(mw, mB)
            for w, z in ((d, 0), (F(1, p), -1)):
                # Signed auxiliary mass -p, one copy A in second slot.
                vstar = -p * w - z
                vA = w
                cost = lambda a, b: max(abs(a), abs(b), abs(a + b))
                assert cost(c * vstar / mu, (1 - c) * vA) <= t
                residue = (-z * pow(nu, -1, mu)) % mu
                uB = residue + mu * ((mB * w - residue) // mu)
                assert (nu * uB + z) % mu == 0 and abs(uB - mB * w) <= mu
                uw = (nu * uB + z) // mu
                new = F(uB, mB)
                u0 = int(new * m0)
                assert delta <= new <= 1 - delta
                assert 0 < uw < mw and 0 < uB < mB and 0 < u0 < m0
                deg = u0 + uw + uB
                assert n - q <= deg <= q
                vB = new * mB - uB
                vw = new * mw - uw
                assert vB == 0 and mu * (vw + new) == -p * new - z
                assert abs((new - w) * p) < F(1, R**27)
                assert cost(c * (vw + new), (1 - c) * new) <= t + F(2, R**27)
                tests += 1
    print("exact short-relation lift tests", tests)


def nested_trials():
    # A one-step correction would fail for these masses.
    shares, first, second = simultaneous(2, 28, 3, F(4, 9))
    assert shares == [F(3, 8), F(3, 8), F(1, 4)] and first == [1, 1, 0]
    assert second == [11, 10, 7]
    # The small-mass branch stays positive even at the closed auxiliary endpoint.
    shares, _, _ = simultaneous(2, 3, 8, F(1, 7))
    assert shares == [F(1, 7)] * 6 + [F(1, 14)] * 2
    for k in (3, 4, 5, 9, 17, 32):
        qs = (F(1, k), F(1, k - 1), F(2, 2 * k - 1), F(1, k) + F(1, 10 * k * (k - 1)))
        for q in qs:
            for m, n in product(
                [0, 1, 2, k // 2, k - 2, k - 1, k, 2 * k - 1, 10**12 + 1],
                [0, 1, k - 1, k, k + 1, 2 * k - 1, 10 * k + 1, 10**16 + 2],
            ):
                simultaneous(m, n, k, q)
            for r, p in [(1, 0), (1, 3), (1, -2), (2, 1), (13, -9), (J, 3)]:
                for sign in (-1, 1):
                    w = 10**9 * k + k // 2
                    lift_prices(k, q, w, k - 1, w + 10, r, p, F(sign, r * J))
    assert stats["nested step grid"] and stats["nested zero grid"]
    assert all(stats["joint " + key] for key in ("progression", "signed pairs", "slack"))
    print("Nested pairs and joint rounding", dict(stats))


def group_trials():
    # Exercise all three cases of the small price-interval estimate.
    for k in (2, 3, 8, 17):
        q = F(2, 2 * k - 1)
        h = height(q)
        H = F(101)
        theta = F(1, 100000)
        nu = F(1, 10**6)
        for ma, mb in ((1, 1), (k // 2, 10**6 + k // 2), (k - 1, k + 2)):
            for a, d, b in [
                (99, 2, 79),
                (10, 40, 100),
                (1, 100, 70),
                (0, 101, 0),
                (50, 50, 80),
            ]:
                x = a - (1 - theta) * d
                if -x > H / 2:
                    # Keep part of the saving for the opposite-end price interval.
                    z = -x - nu * d
                    coeffs = [-F(1), -theta * b / z]
                else:
                    scale = max(abs(x), theta * b) or F(1)
                    coeffs = [x / scale, -theta * b / scale]
                w, (u, v) = scalar([ma, mb], coeffs, k, q, packet_stats)
                ea, eb = error(ma, w, u), error(mb, w, v)
                charge = sum(
                    max(0, x * r - theta * b * s, nu * d * max(0, -r)) for r, s in zip(ea, eb)
                )
                assert charge <= h * H
                counts["three costs"] += 1


def anchor_reserve_trials():
    """Check the one-variable version of the small-margin rounding reserve."""
    for k in (2, 3, 4, 8, 17, 31):
        M = 10**9
        mW = k * (M - 1)
        H = F(20)
        for g in (F(0), F(k, 10 * M)):
            Q = 1 / (k - g)
            h = height(Q)
            hk = height(F(1, k))
            assert H * (hk - h) <= k
            for mA, mB in [(1, 2), (k // 2, k + 1), (3 * k + 1, k // 2), (k - 1, 0)]:
                w, A = unit(mA, k, Q)
                B = top([mB * x for x in w])
                a, b = error(mA, w, A), error(mB, w, B)
                for c, ratio in [(F(1), F(-19)), (F(4), F(2, 3)), (F(10), F(-1))]:
                    lam = combine((-1, a), (-ratio, b))
                    W = top([mW * x - y for x, y in zip(w, lam)])
                    assert min(W) >= 0
                    v = error(mW, w, W)
                    eps = combine((1, v), (-1, lam))
                    assert sum(eps) == 0 and max(eps) - min(eps) <= 1 and price(eps) <= hk
                    first = combine((c, v), (c, a), (c * ratio, b))
                    assert first == combine((c, eps))
                    charge = sum(max(0, x, x + H * y) for x, y in zip(first, a))
                    assert charge <= c * hk + H * h
                    assert charge <= h * (c + H) + k
                    counts["one-variable rounding reserve"] += 1


def run():
    scalar_trials()
    nested_trials()
    denominators()
    progression()
    group_trials()
    anchor_reserve_trials()
    for k in (2, 3, 4, 8, 17, 31):
        for ma, mb in [(1, 1), (k // 2, k // 2), (k + 1, 3), (k - 1, 2 * k)]:
            for shift in (0, k // 2):
                w = 10000 * k + shift - ma - mb
                for S, x, y in [(0, 4, 7), (1, 7, 6), (3, 5, 3), (7, 1, 0)]:
                    H = F(8)
                    permute_small(k, ma, mb, w, 1000, H, S, x, y)
                    for regime in ("large", "small", "balanced"):
                        d = 1 if shift else -1
                        g, b = F(12), F(12) + F(d, 32)
                        aggregate(k, ma, mb, w, F(12), H, S, x, y, g, b, F(1), regime)
    assert counts["negative residuals"] and counts["nonzero rounding reserve"]
    print("Price checks", dict(counts))


if __name__ == "__main__":
    run()
