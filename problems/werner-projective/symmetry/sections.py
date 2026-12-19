"""A second support bound by convex interpolation and a rectangular sweep."""

from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

from spectral import PI, S, cc, check

K = 1 << 55
M = 480
U = 10**12
V = 10**13
J = 1 << 12
A = 288


def upr(a, b):
    return -(-a // b)


def primitive(s, n):
    # max at z = sin(2 atan(t)), t=k/2^23 roughly.
    r = 1 << 23
    l = 0
    h = r

    def sign(t):
        e = r * r + t * t
        return 2 * t * r * J * e ** (s - 1) - n * (r * r - t * t) ** s

    while h > l + 1:
        mid = (h + l) // 2
        if sign(mid) <= 0:
            l = mid
        else:
            h = mid
    check(sign(l) <= 0 <= sign(h))
    # At h use the increasing primitive and at l the decreasing term.
    c = (r * r - h * h) * K // (r * r + h * h)
    z = 2 * r * h * K // (r * r + h * h)
    # atan(t) = pi/4 - atan((1-t)/(1+t)) for t near one.
    invert = 5 * h > 2 * r
    a, b = (r - h, r + h) if invert else (h, r)
    check(2 * a <= b)
    v = 0
    for i in range(34, -1, -1):
        v = K // (2 * i + 1) - v * a * a // (b * b)
    v = v * a // b
    if invert:
        v = PI * K // (4 * S) - v
    v *= 2
    for i in range(2, s + 2, 2):
        v = ((i - 1) * v + z * c ** (i - 1) // K ** (i - 1)) // i
    v += 200
    e = r * r + l * l
    return upr(K * (r * r - l * l) ** 2, 2 * e * e) + upr(n * v, J)


@lru_cache(None)
def support(s):
    H = [primitive(s, i) for i in range(2 * J + 1)]
    check(all(y >= x for x, y in zip(H, H[1:])))
    steps = []
    for i in range(M + 1):
        if i == 0:
            steps.append(K)
        elif i == M:
            steps.append(0)
        else:
            steps.append(upr((cc(i, 2 * M) + 1000) * K, S))
    result = []
    for k in range(2 * A + 1):
        total = 0
        for i, u in enumerate(steps):
            n, b = divmod(u * k * J, A * K)
            if b:
                y = H[n] * (A * K - b) + H[n + 1] * b
            else:
                y = H[n] * A * K
            total += y * (1 if i in (0, M) else 2)
        # I(alpha cos t) has second derivative >= -alpha.
        pay = upr(k * 10 * K, A * 48 * M * M)
        result.append(upr(total, 2 * M * A * K) + pay)
    return result


def item(t, r, y, v, cost):
    g = t["g0"]
    b = t["beta"]
    q = 2 * t["g"]
    d = 2 * t["gamma"]
    check(0 < g < 4 * U and 0 < q < 8 * U and abs(b) < 2 * U and abs(d) < 4 * U)
    check(-1 < r < 1 and -1 < y < 1)
    c = int((v + cost + Q(1, 10**10) - Q(691999, 10**6)) * U * V * V) + 1
    # Use the expanded equation in scaled variables w = V*R and x = V*Y.
    m = int(r * V)
    n = int(y * V)
    return (
        g,
        b * V - 2 * m * g,
        q,
        d * V - 2 * n * q,
        c + g * m * m + q * n * n - b * m * V - d * n * V,
    )


def sweep(s, forms, tol=1):
    price = support(s)
    threshold = V * 691 // 2000
    steps = [(0, V // 2)]
    runs = 0
    failed = []
    while steps:
        lo, hi = steps.pop()
        # Any supporting slope is safe. Use binary search to find a small one.
        a = 0
        b = len(price) - 1
        while a < b:
            k = (a + b) // 2
            if (price[k + 1] - price[k]) * V * A > lo * K:
                b = k
            else:
                a = k + 1
        upper = upr(price[a] * V * A - a * lo * K, A * K)
        if upper < threshold:
            continue
        safe = []
        for g, b, q, d, c in forms:
            z = c + max(lo * (q * lo + d), hi * (q * hi + d))
            sq = b * b - 4 * g * z
            if sq > 0:
                l = isqrt(sq - 1)
                safe.append((upr(-b - l, 2 * g), (l - b) // (2 * g)))
        x = threshold
        for l, h in sorted(safe):
            if l > x:
                break
            if h > x:
                x = h
        if x >= upper:
            runs += 1
        elif hi - lo <= tol:
            failed.append((lo, hi, x, upper))
            if len(failed) > 4:
                break
        else:
            mid = (lo + hi) // 2
            steps.extend([(mid, hi), (lo, mid)])
    return runs, failed
