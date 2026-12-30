"""Exact arithmetic checks for the angular and group-count manuscript.

Only standard-library arithmetic. No spectral factorization implementation.
A slot's norm is certified on the entire interval using a polynomial
inequality. For the Chebyshev construction see also the accompanying proof.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, floor, prod

stats = Counter()


def need(condition, message):
    if not condition:
        raise ArithmeticError(message)


def multiply(u, v):
    result = [0] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            result[i + j] += a * b
    return result


def bernstein_nonnegative(p):
    # Test sign of p on [-1,1] via the Bernstein basis. The substitution
    # x=(s-1)/(s+1) gives coefficients times the binomial factors.
    degree = len(p) - 1
    data = [0] * (degree + 1)
    for j, a in enumerate(p):
        w = [a]
        for k in range(degree):
            w = multiply(w, [-1, 1] if k < j else [1, 1])
        data = [u + v for u, v in zip(data, w)]
    b = [Q(a, comb(degree, j)) for j, a in enumerate(data)]
    stack = [(b, 0)]
    while stack:
        w, depth = stack.pop()
        if min(w) >= 0:
            continue
        need(w[0] >= 0 and w[-1] >= 0 and depth < 30, "w[0] >= 0 and w[-1] >= 0 and depth < 30")
        left, right = [], []
        while w:
            left.append(w[0])
            right.append(w[-1])
            w = [(a + b) / 2 for a, b in zip(w, w[1:])]
        stack.extend([(left, depth + 1), (right[::-1], depth + 1)])


def price_squared(root):
    a, b = root
    return ((1 + a) ** 2 + b**2) / ((1 - a) ** 2 + b**2)


def slot_gain(roots, covered):
    """Exact squared gain over evaluation at 1 on the entire interval."""
    p = [1]
    for a, b in roots:
        p = multiply(p, [a * a + b * b, -2 * a, 1])
    at_left = sum(x * (-1) ** j for j, x in enumerate(p))
    at_right = sum(p)
    h = max(at_left, at_right)
    diff = [-x for x in p]
    diff[0] += h
    bernstein_nonnegative(diff)
    if covered:
        need(at_left <= at_right, "at_left <= at_right")
    stats["slot certificates"] += 1
    return h / at_right


def lower_a(q):
    # B=(1+a)/(1-a), B^(q-1)=2q. Bracket a by rationals.
    scale = 2**44
    l, u = 0, scale
    while l + 1 < u:
        x = (l + u) // 2
        if (scale + x) ** (q - 1) <= 2 * q * (scale - x) ** (q - 1):
            l = x
        else:
            u = x
    return Q(l, scale)


def table(k, q, r, groups, example=False):
    n = k * q
    t = k - r
    counts = (r * q, t * (q - 1), t)
    mu = tuple(Q(x, k) for x in counts)
    need(tuple(map(len, groups)) == counts, "tuple(map(len, groups)) == counts")
    roots = sum(groups, [])
    labels = [i for i, m in enumerate(counts) for _ in range(m)]
    possibilities = [[] for _ in roots]
    thresholds = set()
    for indices in combinations(range(n), q):
        counts = tuple(sum(labels[v] == i for v in indices) for i in range(3))
        radius = max(abs(a - b) for a, b in zip(counts, mu))
        gain = slot_gain([roots[i] for i in indices], counts[2] != 0)
        possibilities[indices[0]].append((sum(1 << v for v in indices), radius, gain))
        thresholds.add(radius)

    @lru_cache(maxsize=None)
    def best(mask, radius):
        if mask == 0:
            return Q(1)
        first = (mask & -mask).bit_length() - 1
        candidates = []
        for group, need, gain in possibilities[first]:
            if need > radius or mask & group != group:
                continue
            after = best(mask ^ group, radius)
            if after is not None:
                candidates.append(gain * after)
        return min(candidates) if candidates else None

    p0, p1 = (sorted(price_squared(z) for z in roots) for roots in groups[:2])
    need(min(p1) > max(p0), "min(p1) > max(p0)")
    for radius in sorted(thresholds):
        full = best((1 << n) - 1, radius)
        if full is None:
            continue
        H, L = min(q, floor(mu[0] + radius)), max(0, ceil(mu[0] - radius))
        M = max(r * (q - H), t * L)
        selected = sorted(p0[: r * q - M] + p1[:M], reverse=True)
        cyclic = [prod(selected[j::r]) for j in range(r)]
        lower = max(1, prod(selected))
        trial = prod(max(1, x) for x in cyclic)
        need(lower <= full <= trial, "lower <= full <= trial")
        need(
            (trial / lower) ** r <= (max(selected) / min(selected)) ** (r * r // 4),
            "(trial / lower) ** r <= (max(selected) / min(selected)) ** (r * r // 4)",
        )
        if min(cyclic) >= 1 or max(cyclic) <= 1:
            need(lower == full == trial, "lower == full == trial")
        if example and M == 0:
            need(full == 1 < trial, "full == 1 < trial")
            stats["strict sorting gaps"] += 1
        if all(z[0] == 0 for z in groups[0]):
            need(full == prod(p1[:M]), "full == prod(p1[:M])")
            stats["weighted exact comparisons"] += 1
        stats["group-radius minima"] += 1


def group_tests():
    for k, q, r in ((3, 2, 1), (3, 3, 2), (4, 2, 2), (4, 3, 3), (3, 4, 2), (5, 2, 3)):
        h = Q(1, 100 * q)
        t = k - r
        a = lower_a(q)
        need(Q(1, 2**44) < h / 20, "Q(1, 2**44) < h / 20")
        for imaginary in (False, True):
            z = [
                (Q(0) if imaginary else h * (-1) ** j / 3, h * (j + 1) / (2 * r * q))
                for j in range(r * q)
            ]
            p = [(a + (-1) ** j * h / 3, h * (j + 1) / (2 * t * q)) for j in range(t * (q - 1))]
            e = [(-1 + (-1) ** j * h / 3, h * (j + 1) / (2 * t)) for j in range(t)]
            need(len(set(z + p + e)) == k * q, "len(set(z + p + e)) == k * q")
            table(k, q, r, [z, p, e])
    groups = [[(Q(v, 800), Q(0)) for v in (-2, -1, 1, 2)], [(Q(3, 5), Q(0))], [(Q(-1), Q(0))]]
    table(3, 2, 2, groups, True)
    print("group and slot checks", dict(stats))


def circle_tests():
    # q=64 bounds suffice for all q>=64 since log(2q)/(q-1) decreases.
    need(
        Q(116, 100) ** 63 < 128**2 < Q(117, 100) ** 63,
        "Q(116, 100) ** 63 < 128**2 < Q(117, 100) ** 63",
    )
    d, c = Q(3, 2), Q(1, 2)
    upper = Q(9, 5)
    need(d * Q(117, 100) * Q(64, 63) < upper, "d * Q(117, 100) * Q(64, 63) < upper")
    x = 1 - c / upper
    need(
        upper / (1 - c / 128) < 1 + x + x * x / 2 + x**3 / 6,
        "upper / (1 - c / 128) < 1 + x + x * x / 2 + x**3 / 6",
    )
    # d=4,c=0 fails at y=2 already for q=64.
    s = Q(2, 64)
    b2 = (1 - s) * Q(116, 100) + s - s * (1 - s)
    need(s * s * b2**63 > 1, "s * s * b2**63 > 1")
    # q=2 outside the large-degree convention for the y_* formula.
    a, y = Q(3, 5), Q(2, 3)
    need((1 + a) / 2 == Q(4, 5) > y, "(1 + a) / 2 == Q(4, 5) > y")
    need(
        y * (1 + a - y) / (2 * (1 - a)) == Q(7, 9), "y * (1 + a - y) / (2 * (1 - a)) == Q(7, 9)"
    )
    print("geometry, compatibility failure and small-q cutoff passed")


def contact_bounds():
    """Check rational margins for the tangent perturbation in Appendix B."""
    n = 2**49
    q, m = n // 2, n - 1
    # 2*atanh(1/3), first two terms and a geometric upper tail.
    low = 2 * (Q(1, 3) + Q(1, 81))
    high = low + 2 * Q(1, 5 * 3**5) / (1 - Q(1, 9))
    need(Q(69, 100) < low < high < Q(7, 10), "Q(69, 100) < low < high < Q(7, 10)")
    small, large = 49 * low / (2 * (q - 1)), 49 * high / (2 * (q - 1))
    need(
        q * (small - small**3 / 3) > 16 and q * large < 18,
        "q * (small - small**3 / 3) > 16 and q * large < 18",
    )
    b, w = Q(18, n), Q(18, 2**24)
    scale, sigma = Q(101, 100), Q(1, 32)
    near = scale * (1 - w) * (1 - 4 * sigma**2 / 6) ** 2 * Q(m, n) ** 2 / (1 + b) ** 2
    deficit = 1 / (1 - sigma / 16) ** 2 + 12 * sigma * b
    need(near > deficit, "near > deficit")
    # Three kernel bounds when |x-b| >= sigma/n.
    smallangle = Q(5, 12) ** 2 * (sigma / 2) ** 2
    medium = Q(1, 12 * 16**2)
    largeangle = Q(1, 2) - Q(5, 32)
    C = 1 + 4 * (1 + b) * n / (16 * m)
    need(
        scale * min(smallangle, medium, largeangle) / w > C,
        "scale * min(smallangle, medium, largeangle) / w > C",
    )
    need(scale * (1 - w) / w**2 > C, "scale * (1 - w) / w**2 > C")
    need(
        (scale + 2 * C * w**2) / (1 - 4 * C * b**2) < Q(1011, 1000),
        "(scale + 2 * C * w**2) / (1 - 4 * C * b**2) < Q(1011, 1000)",
    )
    print("contact margins", float(near - deficit), "far lower factor", float(smallangle / w))


if __name__ == "__main__":
    group_tests()
    circle_tests()
    contact_bounds()
