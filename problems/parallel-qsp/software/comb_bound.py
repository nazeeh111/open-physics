"""Rational verifier for the two continuous maxima on a Gaussian comb.

No polynomial package or floating-point computation. Fixed point intervals use
integer endpoints divided by U. The only inputs to prove_suprema are the two
parameters, proposed maximizing points and two upper bounds.
"""

from math import isqrt

from verify import integer, require

U = 1 << 144
X = 1 << 40
Y = 1 << 42


def mul(a, b):
    v = [x * y for x in a for y in b]
    return min(v) // U, -(-max(v) // U)


def sq(a):
    l, h = a
    lo = 0 if l <= 0 <= h else min(l * l, h * h)
    return lo // U, -(-max(l * l, h * h) // U)


def times(a, n):
    return a[0] * n, a[1] * n


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def root(a):
    return isqrt(U * a[0]), isqrt(U * a[1]) + 1


def divide(a, b):
    require(a[0] >= 0 and b[0] > 0, "ratio signs")
    return a[0] * U // b[1], -(-a[1] * U // b[0])


ONE = (U, U)
FIVE = (5 * U, 5 * U)
SQ5 = root(FIVE)
C = divide(SQ5, times(ONE, 4))
A = root(add(ONE, times(C, 2)))
DEN = sub(add(ONE, C), A)


def cheb(x, k):
    # (T_j,T_{j+1}) updated by appending one binary digit to j.
    a, b = ONE, x
    for bit in bin(k)[2:]:
        odd = sub(times(mul(a, b), 2), x)
        if bit == "0":
            a, b = sub(times(sq(a), 2), ONE), odd
        else:
            a, b = odd, sub(times(sq(b), 2), ONE)
    return a


def at(m, p, x):
    """x is a numerator over U. Return bounds on xR and the normalized square."""
    require(0 <= x <= U // 2, "node outside cover")
    t = cheb((x, x), m // 2)
    z = sub(times(sq(t), 2), ONE)
    band = divide(add(ONE, times(sq(z), 4)), FIVE)
    if m // 4 % 2:
        t = (-t[1], -t[0])
    shape = divide(sub(add(sq(t), C), mul(A, t)), DEN)
    v = sub(ONE, mul((U // 2, U // 2), sq((x, x))))
    acc = ONE
    while p:
        if p & 1:
            acc = mul(acc, v)
        v = sq(v)
        p >>= 1
    return mul((x, x), mul(sq(acc), band)), mul(acc, shape)


def prove_suprema(m, p, record, budget=100000):
    points = record["witness"]
    caps = record["ceilings"]
    require(
        all(type(z) is list and len(z) == 2 for z in (points, caps)),
        "norm record shape",
    )
    lo = []
    hi = []
    for j, (point, cap) in enumerate(zip(points, caps, strict=True)):
        value = at(m, p, integer(point, 0) * (U // X))[j]
        a = value[0] // (U // Y)
        b = integer(cap, 1)
        require(a > 0 and 0 <= b - a <= 4096, "norm precision")
        lo.append(a)
        hi.append(b * (U // Y))
    # [1/2,1] by V<=7/8, B<=1, shape<=30. Both objectives are even
    # after taking the absolute value of xR. No extrapolation from samples.
    require(
        7 ** (2 * p) * U <= hi[0] * 8 ** (2 * p) and 30 * 7**p * U <= hi[1] * 8**p,
        "outer region",
    )
    # On [0,1/2] bound second derivatives, using |T'_j|<=2j, |T''_j|<=4j².
    l = isqrt(p)
    M = 128 * (l + 1 + (m * m + l - 1) // l), 1024 * (p + m * m)

    def upper(x):
        return [v[1] for v in at(m, p, x)]

    # At x <= 1/m, t=cos((m/2) asin(x))>=cos(pi/4)>A-1, hence shape<=1.
    require(caps[1] >= Y, "amplitude below one")
    count = 0
    todo = [(0, U // 2, upper(0), upper(U // 2))]
    while todo:
        count += 1
        require(count <= budget, "continuous proof budget")
        a, b, left, right = todo.pop()
        if all(
            (hi[j] - max(left[j], right[j])) * 8 * U >= M[j] * (b - a) ** 2
            for j in range(1 if b * m <= U else 2)
        ):
            continue
        mid = (a + b) // 2
        require(
            a < mid < b and left[0] <= hi[0] and (a * m <= U or left[1] <= hi[1]),
            "invalid maximum",
        )
        vals = upper(mid)
        todo.extend(((a, mid, left, vals), (mid, b, vals, right)))
    return lo, caps, count
