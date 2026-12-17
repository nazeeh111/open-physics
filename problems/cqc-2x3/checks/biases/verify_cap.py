"""Integer certificate for a supporting family on the unit disk.
A number m in a bound stands for m/D. No external libraries.
"""

from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run Python without -O or -OO for the certificate.")

D = 10**6 << 36
N = 80
S, CUT = 6 * D // 5, 119 * D // 100
LEFT, RIGHT = 9 * D // 40, 39 * D // 40
PAD = D // 1000
assert D % 10**6 == 0
# d = 17/100, L = 1 + d^2 + (2d/3)(1 + 6/19).
nL = (10000 + 289) * 57 + 2 * 17 * 100 * 25
dL = 10000 * 57


def frac(p, q):
    return p * D // q, -(-p * D // q)


A0, A1 = (t - 2 * PAD for t in frac(289 * dL, 10000 * nL))
B0, B1 = frac(-17 * dL, 100 * nL)
C0, C1 = (t - D - 2 * PAD for t in frac(dL, nL))
P = (360000, -210000)
L = (179616, -199168, 89838, -20286)


def poly(c, order):
    return tuple(
        frac(
            a,
            10**6
            * ((i * 2 + 4) if order == 0 else 1)
            * ((i * 2 + 3) if order < 2 else 1),
        )
        for i, a in enumerate(c)
    )


PC = [poly(P, k) for k in range(3)]
LC = [poly(L, k) for k in range(3)]
gco = [frac(1, 2 * j * (2 * j - 1)) for j in range(1, N + 1)]
hco = [frac(1, 2 * j - 1) for j in range(1, N + 1)]
kco = [frac(2 * j - 2, 2 * j - 1) for j in range(2, N + 1)]


def low(a, b):
    return a * b // D


def high(a, b):
    return -((-a * b) // D)


def sq(a):
    return a * a // D


def up(a):
    return -((-a * a) // D)


def imin(l, r):
    return 0 if l <= 0 <= r else min(sq(l), sq(r))


def bot(x, y, z, t):
    return min(x * z, x * t, y * z, y * t) // D


def top(x, y, z, t):
    return -(-max(x * z, x * t, y * z, y * t) // D)


def horner(t, co, sign):
    assert t >= 0
    v = 0
    if sign > 0:
        for _, b in reversed(co):
            v = b - (-v * t // D)
    else:
        for a, _ in reversed(co):
            v = a + v * t // D
    return v


def ev(p, i, x, sg):
    # Evaluate with exact x, nonnegative. v=x^2, fixed-point.
    assert 0 <= x <= D and sg in (-1, 1)
    v = x * x
    u = 0
    for a, b in reversed(p[i]):
        u = (a if sg < 0 else b) - sg * ((-sg * u * v) // (D * D))
    return -sg * ((-sg * u * x ** (4 - i)) // D ** (4 - i))


@lru_cache(None)
def ddiag(x, first, sg):
    # Both functions decrease on [0,1).
    assert 0 <= x < D and sg in (-1, 1)
    r = -sg * ((sg * D**3) // (D * D - x * x))
    if first:
        return r + (A0 if sg < 0 else A1) + ev(PC, 2, x, sg)
    return r + (C0 if sg < 0 else C1) - ev(LC, 2, x, -sg)


@lru_cache(100000)
def minhk(t):
    return horner(t, hco, -1), horner(t, kco, -1)


def lower_box(x, y, z, w):
    # [x,y] x [z,w] intersected with the cap u+v>=CUT.
    # Tighten with a coordinate bound from the disk in the calling routine.
    v = max(x, CUT - w)
    u = max(z, CUT - y)
    # Project the origin onto this box cut by the sloping line.
    if v + u >= CUT:
        t = v * v + u * u
    else:
        j = max(v, min(CUT // 2, CUT - u))
        t = j * j + (CUT - j) ** 2
    if t > D * D:
        return True
    h, k = minhk(t // D)
    a = h + ddiag(y, True, -1)
    c = h + ddiag(w, False, -1)
    if a + low(k, sq(v)) <= 0:
        return False
    # Use monotonicity separately in each term of the determinant correction.
    # Here v and u are lower endpoints for the first and second variable.
    e = (
        low(a, sq(u) if a >= 0 else up(w))
        + low(c, sq(v) if c >= 0 else up(y))
        - high(2 * B1, low(v, u))
    )
    b = a * c - B0 * B0
    return b + k * e >= 0


def hess():
    m, depth = 0, 0
    p = 21 * D // 100
    stack = [(p, 98 * D // 100, p, 98 * D // 100, 0)]
    while stack:
        x, y, z, w, i = stack.pop()
        m += 1
        depth = max(depth, i)
        if y + w < CUT or x * x + z * z > D * D:
            continue
        if lower_box(x, y, z, w):
            continue
        assert i < 53, (x, y, z, w, i)
        if y - x >= w - z:
            v = (x + y) // 2
            stack.extend([(x, v, z, w, i + 1), (v, y, z, w, i + 1)])
        else:
            v = (z + w) // 2
            stack.extend([(x, y, z, v, i + 1), (x, y, v, w, i + 1)])
    return m, depth


def logunit(a, b):
    # 1 <= a/b <= 2. Enclose log(a/b) by the atanh series.
    assert b <= a <= 2 * b
    l, r = frac(a - b, a + b)
    ll, rr = sq(l), up(r)
    f = g = 0
    for j in range(47, 0, -2):
        f = D // j + low(f, ll)
        g = -(-D // j) + high(g, rr)
    assert 18 * D < 8 * 49 * 3**49
    return 2 * low(l, f), 2 * high(r, g) + 1


LOG2 = logunit(2, 1)


def log(a):
    assert 0 < a <= 2 * D
    k = 0
    while a < D:
        k += 1
        a *= 2
    l, r = logunit(a, D)
    return l - k * LOG2[1], r - k * LOG2[0]


@lru_cache(None)
def scalar(x):
    assert 0 <= x <= D
    if x == D:
        return LOG2 + (None, None)
    a, b = log(D + x)
    c, d = log(D - x)
    return (
        ((D + x) * a + (D - x) * c) // (2 * D),
        -(-((D + x) * b + (D - x) * d) // (2 * D)),
        (a - d) // 2,
        -(-(b - c) // 2),
    )


@lru_cache(None)
def axis(x, first, sg):
    # signed even part excluding Buv
    x = abs(x)
    val = -scalar(x)[1 if sg < 0 else 0]
    if first:
        v = ev(PC, 0, x, sg)
        m = A0 if sg < 0 else A1
    else:
        v = -ev(LC, 0, x, -sg)
        m = C0 if sg < 0 else C1
    return val + v - sg * ((-sg * m * x * x) // (2 * D * D))


@lru_cache(None)
def top_hk(t):
    return horner(t, hco, 1), horner(t, kco, 1)


@lru_cache(None)
def plane(x):
    z = S - x
    r = x * x + z * z
    f = high(horner(-(-r // D), gco, 1), -(-r // D))
    f += axis(x, True, 1) + axis(z, False, 1) + high(B1, low(x, z))
    h, _ = minhk(r // D)
    j, _ = top_hk(-(-r // D))
    a = low(h + A0, x) + low(B0, z) - scalar(x)[3] + ev(PC, 1, x, -1)
    b = high(j + A1, x) + high(B1, z) - scalar(x)[2] + ev(PC, 1, x, 1)
    c = low(h + C0, z) + low(B0, x) - scalar(z)[3] - ev(LC, 1, z, 1)
    d = high(j + C1, z) + high(B1, x) - scalar(z)[2] - ev(LC, 1, z, -1)
    assert a <= b and c <= d
    return f, a, b, c, d


def test(x, u, v):
    f, a, b, c, d = plane(x)
    y, w = u - x, v - S + x
    return f + high(a if y < 0 else b, y) + high(c if w < 0 else d, w)


@lru_cache(None)
def slopes(x, y):
    # lower & upper Hessian components in direction (1,-1)
    z, w = S - y, S - x
    m = max(x, min(S // 2, y))
    h, k = minhk((m * m + (S - m) ** 2) // D)
    j, l = top_hk(-(-max(x * x + w * w, y * y + z * z) // D))
    # H11-H12=h+D1-B+k(x-z)x
    # H12-H22=B-h-D2+k(x-z)z
    p, t = bot(k, l, x - w, y - z), top(k, l, x - w, y - z)
    a = h + ddiag(y, True, -1) - B1 + bot(p, t, x, y)
    b = j + ddiag(x, True, 1) - B0 + top(p, t, x, y)
    c = B0 - j - ddiag(z, False, 1) + bot(p, t, z, w)
    d = B1 - h - ddiag(w, False, -1) + top(p, t, z, w)
    assert a <= b and c <= d
    return a, b, c, d


def supports(u, v, target):
    stack = [(LEFT, RIGHT)]
    while stack:
        x, y = stack.pop()
        a, b, c, d = slopes(x, y)
        l = bot(a, b, u - y, u - x) + bot(c, d, v - S + x, v - S + y)
        r = top(a, b, u - y, u - x) + top(c, d, v - S + x, v - S + y)
        if l >= 0:
            if test(y, u, v) > target:
                return False
        elif r <= 0:
            if test(x, u, v) > target:
                return False
        else:
            m = (x + y) // 2
            val = test(m, u, v)
            if val > target:
                return False
            if val + high(max(-l, r), y - m) <= target:
                continue
            assert y - x > 10**5, (x, y, u, v, target)
            stack.extend([(x, m), (m, y)])
    return True


def vertex(u, v, x, z, t, f, h, j):
    # t is the square radius chosen for the univariate tangent.
    v0 = axis(u, True, -1) + axis(v, False, -1)
    v0 += (B0 if u * v >= 0 else B1) * u * v // (D * D)
    a = u * u + v * v - t * D
    b = (u - x) ** 2 + (v - z) ** 2
    return v0 + f + ((h if a >= 0 else j) * a - (j - D // 2) * b) // (2 * D * D)


def check_box(a, b, c, d):
    x, z = (a + b) // 2, (c + d) // 2
    t = min(D, (x * x + z * z) // D)
    f = low(horner(t, gco, -1), t)
    h, j = horner(t, hco, -1), horner(t, hco, 1)
    assert D <= h <= j
    for u in (a, b):
        for v in (c, d):
            r = vertex(u, v, x, z, t, f, h, j)
            if not supports(u, v, r):
                return False
    return True


def planes():
    m, depth = 0, 0
    stack = [(-D, D, -D, D, 0)]
    while stack:
        x, y, z, w, i = stack.pop()
        m += 1
        depth = max(depth, i)
        if x + z > CUT or imin(x, y) + imin(z, w) > D:
            continue
        if check_box(x, y, z, w):
            continue
        assert i < 30, (x, y, z, w, i)
        a, b = (x + y) // 2, (z + w) // 2
        for l, r in ((x, a), (a, y)):
            for s, t in ((z, b), (b, w)):
                stack.append((l, r, s, t, i + 1))
    return m, depth


def main():
    assert 21**2 + 98**2 > 100**2 and 21 * D // 100 + 98 * D // 100 == CUT
    assert LEFT**2 + RIGHT**2 > D**2 and LEFT + RIGHT == S
    assert 0 < A0 <= A1 < D // 40 and -(3 * D // 20) < B0 <= B1 < 0 and C0 <= C1 < 0
    assert (
        D // 2 - 36 * D // 100 - D // 40 > 0
        and (D // 2 - 36 * D // 100 - D // 40) * (D // 2) > (3 * D // 20) ** 2
    )
    for label, task, expected in [
        ("Curvature", hess, (13971, 24)),
        ("Supports", planes, (4033, 11)),
    ]:
        n, h = task()
        assert (n, h) == expected, (label, n, h)
        print(label, "checked", n, "boxes at maximum depth", h, flush=True)
    assert slopes.cache_info().currsize == 1085


if __name__ == "__main__":
    main()
