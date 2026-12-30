"""Independent checks of the three-site family and tilt thresholds.

Use Python 3.12. Run python3 -BSO roots.py. Only exact rational
comparisons determine the outcomes. The table search is independent of
the imported solver and certificate reader used for comparison.
"""

from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm, prod

from radius import solve
from radius_check import verify


def need(flag, *detail):
    if not flag:
        raise ArithmeticError(*detail)


stats = Counter()


def row_product(factors):
    # y=(1+x)/2. Each normalized squared distance is quadratic in y.
    P = [F(1)]
    for real, imag, count in factors:
        g = [(1 + real) ** 2 + imag**2, -4 * (1 + real), 4]
        for _ in range(count):
            nxt = [F(0)] * (len(P) + 2)
            for i, c in enumerate(P):
                for j, d in enumerate(g):
                    nxt[i + j] += c * d
            P = nxt
    return P


def positive(f):
    """Prove f >= 0 on [0,1] by exact Bernstein coefficients and bisection."""
    den = lcm(*(x.denominator for x in f))
    power = [int(den * x) for x in f]
    n = len(f) - 1
    common = factorial(n)
    scaled = [power[j] * (common // comb(n, j)) for j in range(n + 1)]
    c = [sum(scaled[j] * comb(i, j) for j in range(i + 1)) for i in range(n + 1)]
    todo = [(c, 0)]
    while todo:
        data, d = todo.pop()
        if min(data) >= 0:
            continue
        need(
            min(data[0], data[-1]) >= 0 and d < 1600,
            "sign proof failed",
            d,
            n,
            data[0] < 0,
            data[-1] < 0,
        )
        left, right = [], []
        while data:
            sh = len(data) - 1
            left.append(data[0] << sh)
            right.append(data[-1] << sh)
            data = [x + y for x, y in zip(data, data[1:])]
        todo.extend([(left, d + 1), (right[::-1], d + 1)])
        stats["Bernstein bisections"] += 1


def endpoint_norm(factors, side):
    poly = row_product(factors)
    value = sum(poly) if side == 1 else poly[0]
    need(value > 0)
    positive([value - poly[0]] + [-x for x in poly[1:]])
    stats["certified slot norms"] += 1
    return value


def site(q):
    """Use the exact tuning if rational or round B=(1+a)/(1-a) down."""
    if q == 2:
        return F(3, 5)
    if q == 4:
        return F(1, 3)
    den = 1 << 38
    l, h = den, 4 * den + 1
    target = (2 * q) * den ** (q - 1)
    while h > l + 1:
        j = (l + h) // 2
        if j ** (q - 1) <= target:
            l = j
        else:
            h = j
    need(l ** (q - 1) <= target < h ** (q - 1))
    return F(l - den, l + den)


def formula(k, q, r, d):
    """d = k times the allowed radius."""
    totals = (r * q, (k - r) * (q - 1), k - r)
    if any(0 < y % k and d < max(y % k, k - y % k) for y in totals):
        return None
    H = min(q, (r * q + d) // k)
    L = max(0, -((d - r * q) // k))
    return max(r * (q - H), (k - r) * L)


def enumerate_tables(q, k):
    a = site(q)
    gamma = (1 + a) / (1 - a)
    need(gamma ** (q - 1) <= 2 * q)
    rows = [(b, q - b - c, c) for c in range(q + 1) for b in range(q + 1 - c)]
    for b, i, c in rows:
        value = endpoint_norm([(0, 0, b), (a, 0, i), (-1, 0, c)], 1 if c else -1)
        right = (1 - a) ** (2 * i) * 4**c
        need(value == right * gamma ** (0 if c else 2 * i))

    def each(r):
        C = k - r
        totals = (r * q, C * (q - 1), C)
        step = [
            max(abs(k * b - totals[0]), abs(k * i - totals[1]), abs(k * c - C))
            for b, i, c in rows
        ]
        rows_code = {(b, c): idx for idx, (b, i, c) in enumerate(rows)}
        best = {}
        nopt = 0

        def tables(j, B, Fc, start, d, z):
            nonlocal nopt
            if j == 1:
                last = rows_code.get((B, Fc))
                if last is None or last < start:
                    return
                price = z + (q - B if not Fc else 0)
                radius = max(d, step[last])
                best[radius] = min(price, best.get(radius, price))
                stats["unlabeled count tables"] += 1
                if r == 1:
                    need(k * price >= (k - 1) * q - radius)
                if not price:
                    nopt += 1
                    need(radius == max(r, k - r) * q)
                return
            for h in range(start, len(rows)):
                b, i, c = rows[h]
                if c * j > Fc:
                    break
                if b > B or i > j * q - B - Fc:
                    continue
                tables(j - 1, B - b, Fc - c, h, max(d, step[h]), z + (i if c == 0 else 0))

        tables(k, r * q, C, 0, 0, 0)
        need(nopt == 1, k, q, r, nopt)
        price = None
        for d in range((k - 1) * q + 1):
            if d in best:
                price = best[d] if price is None else min(price, best[d])
            need(price == formula(k, q, r, d), "radius profile", k, q, r, d, price)
            case = (k, q, r, F(d, k))
            certificate = solve(*case)
            report = verify(*case, certificate)
            need(report["feasible"] == (price is not None), case)
            need(report.get("forced_count") == price, case)
            stats["radius comparisons"] += 1
        stats["instances"] += 1

    for r in range(1, k):
        each(r)


def shapes():
    for k in range(2, 8):
        for q in range(2, {2: 13, 3: 11, 4: 10, 5: 9, 6: 8, 7: 6}[k]):
            enumerate_tables(q, k)


def all_partitions(ids, k, q):
    from itertools import combinations

    if k == 1:
        yield (ids,)
        return
    for other in combinations(ids[1:], q - 1):
        first = (ids[0],) + other
        rest = tuple(i for i in ids[1:] if i not in other)
        for parts in all_partitions(rest, k - 1, q):
            yield (first,) + parts


def split_groups():
    """A feasible radius of zero can cost more after roots move."""
    from itertools import combinations

    for q in range(2, 7):
        tau = F(1, 2 * q)
        ids = tuple(range(2 * q))
        roots = [(tau, F(0)), (-tau, F(0))]
        roots += [(F(0), 1 + tau * j / (2 * q - 3)) for j in range(2 * q - 2)]
        need(len(set(roots)) == 2 * q)
        need(all(x == 0 and abs(y - 1) <= tau for x, y in roots[2:]))
        need(2 * tau < 1)
        full = endpoint_norm([(*z, 1) for z in roots], 1)
        norms = {}
        for slot in combinations(ids, q):
            side = -1 if 0 in slot and 1 not in slot else 1
            norms[slot] = endpoint_norm([(*roots[i], 1) for i in slot], side)
        expected = ((1 + tau) / (1 - tau)) ** 2
        observed = {0: set(), 1: set()}
        for a, b in all_partitions(ids, 2, q):
            deviation = abs(sum(i < 2 for i in a) - 1)
            observed[deviation].add(norms[a] * norms[b] / full)
            stats["two-group partitions"] += 1
        need(observed == {0: {expected}, 1: {F(1)}} and expected > 1)
        stats["nonzero prices at zero radius"] += 1


def real_groups():
    """A six-root example with three disjoint real groups, as in the README."""
    from itertools import combinations

    b = F(101, 100)
    exponents = (-10, -9, -4, -3, 7, 19)
    centers = (F(-74, 1000), F(-4, 1000), F(65, 1000))
    tau = F(31, 1000)
    roots = [(b**s - 1) / (b**s + 1) for s in exponents]
    need(len(set(roots)) == 6 and max(map(abs, roots)) < F(1, 10))
    need(all(right - left > 2 * tau for left, right in zip(centers, centers[1:])))
    need(all(abs(x - centers[i // 2]) <= tau for i, x in enumerate(roots)))
    ids = tuple(range(6))
    full = endpoint_norm([(x, 0, 1) for x in roots], 1)
    norms = {}
    for slot in combinations(ids, 3):
        side = -1 if sum(exponents[i] for i in slot) > 0 else 1
        norms[slot] = endpoint_norm([(roots[i], 0, 1) for i in slot], side)
    prices = []
    constrained = []
    for left, right in all_partitions(ids, 2, 3):
        value = norms[left] * norms[right] / full
        need(value == b ** (2 * abs(sum(exponents[i] for i in left))))
        prices.append(value)
        if len({i // 2 for i in left}) == 3:
            constrained.append(value)
    need(len(prices) == 10 and len(constrained) == 4)
    need(min(prices) == 1 and min(constrained) == b**10)
    stats["three-group partitions"] += len(prices)
    stats["zero-radius partitions"] += len(constrained)


def weighted():
    from itertools import combinations

    for k, q in [(2, 3), (2, 4), (2, 5), (2, 6), (3, 2), (3, 3), (4, 2), (5, 2)]:
        for r in range(1, k):
            t = k - r
            # Distinct nonreal sites in three groups, each price rational
            # after squaring and exponentiating. All real parts in A positive.
            roots = [(0, F(j + 1, 2 * q)) for j in range(r * q)]
            roots += [(F(j + 1, 100 * q * q), F(j + 2, 9 * q)) for j in range(t * (q - 1))]
            roots += [(-1, F(j + 1, 200 * q * q)) for j in range(t)]
            labels = [0] * (r * q) + [1] * (t * (q - 1)) + [2] * t
            ids = tuple(range(k * q))
            need(len(roots) == len(set(roots)) == len(labels) == len(ids))
            for x, y in roots[r * q : -t]:
                for v, w in roots[-t:]:
                    endpoint_norm([(x, y, q - 1), (v, w, 1)], 1)
            norm = {}
            for slot in combinations(ids, q):
                cids = [labels[i] for i in slot]
                norm[slot] = endpoint_norm(
                    [(*roots[i], 1) for i in slot], 1 if 2 in cids else -1
                )
            full = F(1)
            for x, y in roots:
                full *= (1 - x) ** 2 + y * y
            prices = sorted(
                ((1 + x) ** 2 + y * y) / ((1 - x) ** 2 + y * y) for x, y in roots[r * q : -t]
            )
            totals = [r * q, t * (q - 1), t]
            by_radius = {}
            for parts in all_partitions(ids, k, q):
                score = 1 / full
                radius = 0
                for slot in parts:
                    score *= norm[slot]
                    g = [labels[i] for i in slot]
                    radius = max(radius, *[abs(k * g.count(i) - totals[i]) for i in range(3)])
                by_radius[radius] = min(score, by_radius.get(radius, score))
                stats["weighted distinct partitions"] += 1
            value = None
            for d in range((k - 1) * q + 1):
                if d in by_radius:
                    value = min(by_radius[d], value) if value is not None else by_radius[d]
                m = formula(k, q, r, d)
                expected = None
                if m is not None:
                    expected = F(1)
                    for p in prices[:m]:
                        expected *= p
                need(value == expected, k, q, r, d)
                stats["weighted minima"] += 1


def perturbed():
    from itertools import combinations
    from random import Random

    rng = Random(123043)
    eta = F(1, 100)
    for k, q in ((2, 2), (2, 4), (3, 2), (3, 4), (4, 2)):
        tau = eta / q
        a = site(q)
        for r in range(1, k):
            t = k - r
            ids = tuple(range(k * q))
            labels = [0] * (r * q) + [1] * (t * (q - 1)) + [2] * t
            loc = [F(0), a, F(-1)]
            totals = [labels.count(i) for i in range(3)]
            for _ in range(3):
                roots = []
                for i in labels:
                    z = F(rng.randrange(-12, 13), 13)
                    delta_x = tau * (1 - z * z) / (1 + z * z) * (-1 if rng.randrange(2) else 1)
                    delta_y = tau * 2 * z / (1 + z * z)
                    roots.append((loc[i] + delta_x, delta_y))
                values = []
                full = F(1)
                for x, y in roots:
                    denom = (1 - x) ** 2 + y * y
                    full *= denom
                    values.append(((1 + x) ** 2 + y * y) / denom)
                rights = {}
                radii = {}
                for row in combinations(ids, q):
                    costs = F(1)
                    endpoint = 1
                    group = []
                    for j in row:
                        x, y = roots[j]
                        costs *= values[j]
                        endpoint *= (1 - x) ** 2 + y * y
                        group.append(labels[j])
                    radii[row] = max(abs(k * group.count(i) - totals[i]) for i in range(3))
                    peak = endpoint_norm(
                        [(*roots[i], 1) for i in row],
                        -1 if 2 not in group and costs > 1 else 1,
                    )
                    score = peak / endpoint
                    need(score == (1 if 2 in group else max(1, costs)))
                    rights[row] = score
                fullmax = max(F(1), prod(values))
                certified = endpoint_norm([(*z, 1) for z in roots], -1 if fullmax > 1 else 1)
                need(certified / full == fullmax)
                by_radius = {}
                for parts in all_partitions(ids, k, q):
                    scale = prod(rights[row] for row in parts) / fullmax
                    p0 = sum(
                        sum(labels[i] == 1 for i in row)
                        for row in parts
                        if not any(labels[i] == 2 for i in row)
                    )
                    exact = ((1 + a) / (1 - a)) ** (2 * p0)
                    # ln x <= x-1 bounds both sides of the claimed difference.
                    need(max(scale / exact, exact / scale) - 1 < 2 * 16 * k * eta)
                    d = max(radii[row] for row in parts)
                    by_radius[d] = min(scale, by_radius.get(d, scale))
                    stats["independently perturbed partitions"] += 1
                priceA = sorted(values[r * q : -t])
                priceB = sorted(values[: r * q])
                best = None
                for d in range((k - 1) * q + 1):
                    if d in by_radius:
                        best = min(by_radius[d], best) if best is not None else by_radius[d]
                    m = formula(k, q, r, d)
                    if m is None:
                        need(best is None)
                        continue
                    exact = ((1 + a) / (1 - a)) ** (2 * m)
                    need(max(best / exact, exact / best) - 1 < 2 * 7 * r * eta)
                    selected = sorted(priceA[:m] + priceB[: r * q - m], reverse=True)
                    lower = max(F(1), prod(selected))
                    cycle = [prod(selected[j::r]) for j in range(r)]
                    need(max(cycle) / min(cycle) <= max(selected) / min(selected))
                    upper = prod(max(F(1), w) for w in cycle)
                    need(lower <= best * fullmax <= upper)
                    if r == 1:
                        need(best * fullmax == lower)
                    need(
                        (upper / lower) ** r <= (max(selected) / min(selected)) ** (r * r // 4)
                    )
                    stats["independently perturbed minima"] += 1


def bracket(q):
    den = 1 << 38
    a = site(q)
    b = (1 + a) / (1 - a)
    if b ** (q - 1) == 2 * q:
        return a, a
    c = b + F(1, den)
    need(b ** (q - 1) < 2 * q < c ** (q - 1))
    return a, (c - 1) / (c + 1)


def extrema(a, b, c, left, mid, center, side):
    """Proof by exact signs of the strictly decreasing slope on each real gap."""
    poles = [(z, m) for z, m in ((left, a), (mid, b), (center, c)) if m]

    def at(x):
        return prod(abs(x - z) ** m for z, m in poles)

    def slope(x):
        return sum(m / (x - z) for z, m in poles)

    target = at(F(side))
    need(target > 0 and at(-F(side)) <= target)
    points = sorted(set([F(-1), F(1)] + [z for z, _ in poles if -1 < z < 1]))
    for l, h in zip(points, points[1:]):
        if at(l) and slope(l) <= 0 or at(h) and slope(h) >= 0:
            continue
        for _ in range(32):
            x = (l + h) / 2
            g = slope(x)
            if not g:
                l = h = x
                break
            if g > 0:
                l = x
            else:
                h = x
        bound = prod(max(abs(l - z), abs(h - z)) ** m for z, m in poles)
        need(bound <= target, "gap maximum", poles, l, h)
    stats["real shifted continuous norms"] += 1


def E(x):
    return (1 + x) / (1 - x)


def thresholds():
    from itertools import product

    for q in (64, 128, 256):
        al, ah = bracket(q)
        for qtau in [F(1, 8), F(1, 3), F(2, 5), F(3, 7), F(1, 2), F(1), F(9, 8)]:
            tau = qtau / q
            if 2 * tau >= al:
                continue
            need(E(ah + tau) ** (q - 2) * (tau / (2 - tau)) ** 2 < 1)

            # Both threshold tests are monotone in the largest allowed row count.
            # Determine the last accepted count using an exact lower and upper site.
            def caps(A, q=q, tau=tau):
                def condition(x, i):
                    if i == 0:
                        return E(A - tau) ** x <= E(tau) ** (q - x)
                    return E(A + tau) ** (q - 1 - x) * E(tau) ** x * tau >= 2 - tau

                out = []
                for i in (0, 1):
                    lo, hi = -1, q + 1 - i
                    while lo + 1 < hi:
                        t = (lo + hi) // 2
                        if condition(t, i):
                            lo = t
                        else:
                            hi = t
                    out.append(lo)
                return out

            I0, J0 = caps(al)
            need([I0, J0] == caps(ah), "comparison ambiguity", q, tau)
            # The real extremizers use the lower dyadic site approximation.
            # Verify their peaks without any vertex or clipped-cost rule.
            need(I0 >= 0)
            extrema(q - I0, I0, 0, -tau, al - tau, F(-1), 1)
            extrema(0, q - 1, 1, -tau, al - tau, F(-1), 1)
            if J0 >= 0:
                extrema(J0, q - 1 - J0, 1, tau, al + tau, -1 + tau, -1)
                extrema(0, q - 1, 1, tau, al + tau, -1 + tau, -1)
            for k in (2, 3, 5, 9, 25, 10**6):
                choices = {1, k - 1, k // 2, max(1, k // 3)}
                for r, D in product(choices, (1, q // 8, q // 4, q // 2, q)):
                    t = k - r
                    M = formula(k, q, r, k * D)
                    iu = (M + r - 1) // r
                    jc = (M + t - 1) // t
                    need(M <= r * t * q // k and jc < q and iu <= q)
                    # Feasibility from independently calculated count intervals
                    # for a representative of each class. A covered slot has one
                    # endpoint copy, an uncovered slot has none.
                    mu = r * q
                    nu = t * (q - 1)
                    bmin = max(0, -((D * k - mu) // k))
                    bmax = min(q, (D * k + mu) // k)
                    amin = max(0, -((D * k - nu) // k))
                    amax = min(q, (D * k + nu) // k)

                    def feasible(
                        m, n, q=q, t=t, r=r, amin=amin, amax=amax, bmin=bmin, bmax=bmax
                    ):
                        lo = max(amin, q - bmax)
                        hi = min(amax, q - bmin, m)
                        low = max(bmin, q - 1 - amax)
                        high = min(bmax, q - 1 - amin, n)
                        return (
                            lo <= hi
                            and low <= high
                            and max(r * lo, t * low) <= min(r * hi, t * high)
                        )

                    need((iu <= I0) == feasible(I0, q))
                    need((jc <= J0) == feasible(q, J0))
                    stats["lossless threshold count pairs"] += 1
                    stats["blocked at both ends"] += iu > I0 and jc > J0


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cpower(z, m):
    out = (1, 0)
    while m:
        if m & 1:
            out = cmul(out, z)
        z = cmul(z, z)
        m //= 2
    return out


def phase_bracket():
    for q in (8, 16, 32, 64, 128):
        a = site(q)
        for k in (2, 3, 5):
            for r in sorted({1, k - 1}):
                n = q * k
                t = k - r
                m = r * q
                h = t * (q - 1)
                masses = (m, h, t)
                for frac in (F(1, 8), F(1, 4), F(3, 8), F(1, 2)):
                    if frac == F(1, 2) and r == t:
                        continue
                    tau = a * frac
                    centers = (F(0), a, F(-1))
                    near = tau**m * (a - tau) ** h * (1 + tau) ** t
                    far = tau**h * (a - tau) ** m * (1 + a - tau) ** t
                    left = near < far or near == far and m >= h
                    target = min(near, far)
                    center = F(0) if left else a
                    direction = 1 if left else -1
                    ref = center + direction * tau
                    # Rotate the radius until the real part of P changes sign.
                    # The total product has no zero on this arc. At an intermediate
                    # point R is negative real, so adding that absolute value to R
                    # puts a pair of nonreal zeros exactly on the circle.
                    for j in range(1, 32):
                        z = F(j, 4 * n)
                        x = center + direction * tau * (1 - z * z) / (1 + z * z)
                        y = direction * tau * 2 * z / (1 + z * z)
                        v = (1, 0)
                        upper = F(1)
                        for c, l in zip(centers, masses):
                            den = lcm((x - c).denominator, y.denominator)
                            v = cmul(v, cpower((int((x - c) * den), int(y * den)), l))
                            upper *= max((ref - c) ** 2, (x - c) ** 2 + y * y) ** l
                        if v[0] * (-1) ** h <= 0:
                            need(upper <= (1 + F(200, n)) * target**2)
                            stats["exact boundary ejections"] += 1
                            break
                    else:
                        raise ArithmeticError("phase bracket", q, k, r, frac)


def bump(n):
    # The Chebyshev average on a half band of odd frequencies.
    p = [1]
    f = [0, 1]
    odd = []
    sumsq = [F(0)] * (2 * n + 1)
    for j in range(1, n + 1):
        if j % 2 and j * 2 >= n:
            odd.append((j, f))
            for i, x in enumerate(f):
                for l, y in enumerate(f):
                    sumsq[i + l] += x * y
        old = p
        p, f = f, [0] + [2 * x for x in f]
        for i, x in enumerate(old):
            f[i] -= x
    return odd[-1], [v / len(odd) for v in sumsq]


def affine(f, a, b):
    # Coefficients after y = a+b*x.
    out = [F(0)] * len(f)
    for j, x in enumerate(f):
        for i in range(j + 1):
            out[i] += x * comb(j, i) * a ** (j - i) * b**i
    return out


def touch():
    # Independent exact nonnegativity certificate at the common boundary.
    for q in (4, 8, 16, 32):
        k = 2
        n = k * q
        m, h, t = q, q - 1, 1
        b = site(q) / 2
        (j, T), D = bump(n)
        goal = [x for x in D]
        goal[2] -= F(n * n, 100)
        positive(affine(goal, F(0), F(1, n)))
        goal = [x for x in D]
        goal[0] -= F(1, 100)
        positive(affine(goal, F(1, n), 1 - F(1, n)))
        stats["kernel inequalities"] += 2
        # Round b sqrt(n) up slightly, preserving the asymptotic scale.
        omega = b * F(isqrt(n << 40) + 1, 1 << 20)
        need(0 < omega < 1 and omega**2 >= n * b * b)
        W = [x * omega for x in D]
        for l, x in enumerate(T):
            for h0, v in enumerate(T):
                W[l + h0] += (1 - omega) * x * v
        weight = F(6, n) / (b * b)
        slope = F(2 * (m - h)) / b + F(2 * t) / (1 + b)
        S = [F(1)]
        for c, z in ((2 * m, (1 + b) / b), (2 * h, -(1 + b) / b), (2 * t, F(1))):
            for _ in range(c):
                S = [x + v * z for x, v in zip(S + [F(0)], [F(0)] + S)]
        S[0] -= 1
        for i, x in enumerate(T):
            S[i] -= slope * (1 + b) * F((-1) ** ((j - 1) // 2), j) * x
        for i, x in enumerate(W):
            S[i] += weight * x
        need(S[0] == S[1] == 0 and S[-1] > 0)
        # Outside |y|<=1, |T_j|>=1 and W>=(1-omega) T_j^2 suffice.
        positive(S[2:])
        positive([x * (-1) ** i for i, x in enumerate(S[2:])])
        need(weight * (1 - omega) >= 1 + slope * (1 + b) / j)
        stats["certified tangent perturbations"] += 1


def main():
    for trial in (
        shapes,
        split_groups,
        real_groups,
        weighted,
        perturbed,
        thresholds,
        phase_bracket,
        touch,
    ):
        before = stats.copy()
        trial()
        print(trial.__name__, dict(stats - before))


if __name__ == "__main__":
    main()
