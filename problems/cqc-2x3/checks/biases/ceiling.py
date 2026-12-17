"""Integer disk and mean tests for the two-ensemble upper bound."""

from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

S = 10**8
R = 12
B = R * S * 2**35
N = 28
GOAL = 300


def lo(x):
    return x.numerator * B // x.denominator


def hi(x):
    return -lo(-x)


def up(k, b=B):
    return -(-k // b)


def log1(a, b):
    """Bounds log(a/b) given b <= a <= 2b."""
    assert b <= a <= 2 * b and b > 0
    z = (a - b) * B // (a + b)
    w = up((a - b) * B, a + b)
    s, t = z * z // B, up(w * w)
    p = q = 0
    for j in range(2 * N - 1, 0, -2):
        p = B // j + p * s // B
        q = up(B, j) + up(q * t)
    return 2 * z * p // B, up(2 * w * q) + 1


assert 18 * B < 8 * (2 * N + 1) * 3 ** (2 * N + 1)
LN2 = log1(2, 1)


def logn(a):
    assert 0 < a <= 2 * B
    j = 0
    while a < B:
        a *= 2
        j += 1
    l, h = log1(a, B)
    return l - j * LN2[1], h - j * LN2[0]


@lru_cache(120000)
def stat(t):
    """g(t/B) and atanh(t/B), in units 1/B."""
    assert 0 <= t <= B
    if t == B:
        return LN2 + (None, None)
    if t == 0:
        return 0, 0, 0, 0
    d, e = logn(B + t)
    p, q = logn(B - t)
    return (
        ((B + t) * d + (B - t) * p) // (2 * B),
        up((B + t) * e + (B - t) * q, 2 * B),
        (d - q) // 2,
        up(e - p, 2),
    )


@lru_cache(150000)
def hlow(t):
    z = isqrt(t)
    return max(B, stat(z)[2] * B // z) if z else B


@lru_cache(80000)
def parts(x):
    """For weights 1, g''-1, return both values and lower slopes in that order."""
    x = max(0, x)
    vl, vu, dl = [], [], []
    wl, wu, el = [], [], []
    prev = (0, 0, 0, 0, 0, 0, 0)
    for j in range(1, R):
        t = min(x, j * B // R)
        g, G, a, A = stat(t)
        z = x - t
        m = t * (2 * x - t)
        p = m // (2 * B)
        q = up(m, 2 * B)
        s = g + z * a // B - q
        r = G + up(z * A) - p
        a, A = a - t, A - t
        u, v, k, l, w, b, c = prev
        vl.append(p - v)
        vu.append(q - u)
        dl.append(t - w)
        wl.append(s - l)
        wu.append(r - k)
        el.append(a - c)
        prev = p, q, s, r, t, a, A
    return tuple(vl + wl), tuple(vu + wu), tuple(dl + el)


def dot(l, r):
    return sum(x * y for x, y in zip(l, r))


def weights(row):
    """Rational coefficients of u^2/2, uv, v^2/2 multiplied by S."""
    ws = row[6:31]
    assert min(ws) >= 0 and sum(ws) + row[31] == S and 0 <= row[31] <= S
    a = b = c = F(0)
    for i, v in enumerate(ws):
        if not v or not i:
            continue
        d = F(i, 100)
        t = (
            (10000 + i * i) * 10 + isqrt(100 * (10000 + i * i) ** 2 + 8000000 * i * i)
        ) // (2 * i)
        # t=floor(1000*(d+1/d+sqrt((d+1/d)^2+8))/2).
        t = F(t, 1000)
        assert t >= 1 and d * (t - 2 / t) <= 1 + d * d
        L = 1 + d * d + 2 * d / 3 * (1 + 2 / t)
        a += v * d * d / L
        b -= v * d / L
        c += v * (1 / L - 1)
    assert a >= 0 and b <= 0 and c <= 0
    return a, b, c


def make(row):
    assert len(row) == 32 + 8 * (R - 1) and all(type(k) is int for k in row)
    A, J, C = weights(row)
    a, j, k, c = lo(A), lo(J), hi(J), lo(C)
    q, r, w, s, t, u = row[:6]
    b = [[], []]
    e = [[], []]
    for l in range(2):
        for z, h in enumerate([row[31], S]):
            i = 32 + (R - 1) * (4 * l + 2 * z)
            for b1, e1 in zip(row[i : i + R - 1], row[i + R - 1 : i + 2 * (R - 1)]):
                assert 0 <= e1 <= b1 <= h
                assert 3 * ((h - e1) ** 2 + b1 * b1) + 2 * b1 * (h - e1) <= 3 * h * h
                b[l].append(b1)
                e[l].append(e1)
    front = (a, j, k, c)
    left = (front, q, r, w, tuple(b[0]), tuple(e[1]))
    right = (front, s, t, u, tuple(b[1]), tuple(e[0]))
    m = hi((A + C) / 2)
    h = hi(2 * J)
    assert A + C <= 0 and J <= 0
    return (left, right), (
        q + t,
        r + s,
        w + u,
        m,
        h,
        *[tuple(x - y for x, y in zip(bi, ei)) for bi, ei in zip(b, e)],
    )


def lowbox(a, b, t, i, j, active):
    """On an unsigned box with two fixed signs. All a,b,t in units 1/B."""
    w = a * a + b * b
    if w >= B * B:
        return []
    h = hlow(w)
    f = stat(isqrt(w))[0] - stat(a)[1] - stat(b)[1]
    dx = h * a // B - stat(a)[3]
    dz = h * b // B - stat(b)[3]
    P, _, D = parts(i * a)
    E = parts(j * b)[1]
    L = parts(j * (b + t))[1]
    bad = []
    for T in active:
        (A, J, K, C), p, q, r, z, e = T
        # Lower tangent of F on the positive quadrant and of A times u^2/2.
        # For i < 0 the P value and slope are both zero.
        w0 = (
            S * f + dot(z, P) + r * B - p * i * a - q * j * b + A * a * a // (2 * B * B)
        )
        wx = (S * dx + dot(z, D) - p * i) * t // B + A * a * t // (B * B)
        wy = (S * dz - q * j) * t // B
        # bilinear term exact at each corner
        cross = J if i * j > 0 else -K
        w1 = w0 - dot(e, E) + C * b * b // (2 * B * B)
        w2 = w0 + wy - dot(e, L) + C * (b + t) ** 2 // (2 * B * B)
        if (
            min(
                w1 + cross * a * b // (B * B),
                w1 + wx + cross * (a + t) * b // (B * B),
                w2 + cross * a * (b + t) // (B * B),
                w2 + wx + cross * (a + t) * (b + t) // (B * B),
            )
            < 0
        ):
            bad.append(T)
    return bad


def check_lower(planes):
    box = 0
    passes = 0
    mx = 0
    for i in (1, -1):
        for j in (1, -1):
            stack = [(0, 0, B, 0, planes)]
            while stack:
                a, b, t, n, P = stack.pop()
                box += 1
                mx = max(mx, n)
                bad = lowbox(a, b, t, i, j, P)
                if not bad:
                    passes += 1
                    continue
                assert n < 23, (
                    i,
                    j,
                    a,
                    b,
                    t,
                    planes.index(bad[0]),
                    "failing affine bound",
                )
                assert t % 2 == 0
                t //= 2
                for x in (a, a + t):
                    for z in (b, b + t):
                        stack.append((x, z, t, n + 1, bad))
    assert (box, passes, mx) == (21520, 16141, 11)
    print(
        len(planes),
        "planes,",
        box,
        "boxes,",
        passes,
        "terminal boxes, depth",
        mx,
        flush=True,
    )


@lru_cache(200000)
def cost(x, p):
    return dot(p, parts(x)[1])


def test(box, f, t):
    a, b, c, d = box
    p, q, w, k, g, l, r = t
    # k bounds (A+C)/2 from above, g bounds 2J. Use the tangent of
    # the concave quadratic part at the lower corner (a,c).
    for x, z, y in ((a, c, f[0]), (b, d, f[1]), (a, d, f[2]), (b, c, f[3])):
        v = (
            2 * y * S
            + w * B
            - p * x
            - q * z
            + up(k * (a * (2 * x - a) + c * (2 * z - c)) + g * x * z, B * B)
        )
        if GOAL * v >= 2 * S * LN2[0]:
            return False
        v += cost(x, l) + cost(z, r)
        if GOAL * v >= 2 * S * LN2[0]:
            return False
    return True


@lru_cache(150000)
def topF(x, z):
    t = x * x + z * z
    y = isqrt(t)
    return stat(y + int(y * y < t))[1] - stat(x)[0] - stat(z)[0]


def check_upper(rows):
    box = [(0, B, 0, B, 0)]
    seen = exc = passed = depth = 0
    while box:
        a, b, c, d, n = box.pop()
        seen += 1
        depth = max(n, depth)
        if a + c >= 6 * B // 5 or a * a + c * c >= B * B or b < c:
            exc += 1
            continue
        if b * b + d * d <= B * B:
            f = topF(a, c), topF(b, d), topF(a, d), topF(b, c)
        else:
            f = (LN2[1] - stat(a)[0] - stat(c)[0],) * 4
        if f[1] * GOAL < LN2[0] or any(test((a, b, c, d), f, t) for t in rows):
            passed += 1
            continue
        assert n < 20, (a, b, c, d, n)
        assert (a + b) % 2 == 0 and (c + d) % 2 == 0
        x = (a + b) // 2
        z = (c + d) // 2
        for l, r in ((a, x), (x, b)):
            for s, t in ((c, z), (z, d)):
                box.append((l, r, s, t, n + 1))
    assert (seen, passed, exc, depth) == (3681, 2404, 357, 14)
    print(
        len(rows),
        "rows,",
        seen,
        "boxes,",
        passed,
        "certified,",
        exc,
        "excluded, depth",
        depth,
        flush=True,
    )


def run():
    text = Path(__file__).with_name("planes.txt").read_text(encoding="ascii")
    rows = [make([int(q) for q in line.split()]) for line in text.splitlines()]
    assert len(rows) == 34
    check_lower([v for pair, row in rows for v in pair])
    check_upper([row for pair, row in rows])
    print("The excess is strictly below 1/300 bit, using Theorem 1.1 on the cap.")


if __name__ == "__main__":
    run()
