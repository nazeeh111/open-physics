"""Integer proof of a continuous amplitude and azimuth cover."""

from fractions import Fraction as F
from math import atan2, comb, factorial, isqrt, lcm

U = 10**9
END = 523_599_000
MAX_XY = 640_000_000
S = 10**6
BANDS = (
    (0, 18500),
    (62000, 19500),
    (70000, 20400),
    (74000, 20900),
    (78000, 21600),
    (82000, 22600),
    (86000, 23500),
    (90000, 24500),
)
LIMIT = 4 * U * U // 10


def require(b, why):
    if not b:
        raise ValueError(why)


def necessary(hi):
    return max(d for a, d in BANDS if hi * S > 4 * (a - d) * U * U)


def coefficients():
    # r atan r <= r^2 - r^4/3 + ... + r^14/13, at r=5/4 times the trial wave
    unit = lcm(1, 3, 5, 7, 9, 11, 13) * (8 * U) ** 14
    rows = []
    for j in range(1, 8):
        z = (-1) ** j * 5 ** (2 * j) * (unit // ((2 * j - 1) * (8 * U) ** (2 * j)))
        rows.append(
            tuple(
                z * comb(2 * j, 2 * i) * comb(2 * i, i) * comb(2 * (j - i), j - i)
                for i in range(j + 1)
            )
        )
    return unit, rows


SCALE, MOMENTS = coefficients()


def excluded(x, y):
    # Lower left corner. The dual inequality is linear increasing in the actual amplitudes.
    s = x * x + y * y
    if s >= LIMIT:
        return True
    if s * 100 < 28 * U * U:
        return False
    p = [x ** (2 * i) for i in range(8)]
    q = [y ** (2 * i) for i in range(8)]
    total = 5 * s * (SCALE // (4 * U * U))
    for j, row in enumerate(MOMENTS, 1):
        total += sum(k * p[i] * q[j - i] for i, k in enumerate(row))
    return total * 5 >= SCALE


def axis(header):
    a, b, c, r, d, *rest = header
    # Only a rough guess is needed. Its accuracy is proved below.
    y = isqrt(b * b + c * c)
    angle = round(atan2(c, b) * U)
    require(0 <= a <= U and 0 <= y <= U and abs(angle) < U, "axis range")
    q = F(angle, U)
    co = sum((-1) ** j * q ** (2 * j) / factorial(2 * j) for j in range(9))
    si = sum((-1) ** j * q ** (2 * j + 1) / factorial(2 * j + 1) for j in range(9))
    # At |q|<1 the two first omitted terms are bounded by 1/17!.
    require(
        abs(b - y * co) + abs(c - y * si) + F(2 * U, factorial(17)) <= 8,
        "axis approximation",
    )
    require(0 < r <= 120000 and d in {z for _, z in BANDS}, "radius or excess")
    return a, y, angle, r * (U // S) - 8, d


def distance(a, l, h):
    return max(l - a, a - h, 0)


def arcs(box, records):
    x, X, y, Y = box
    lo, hi = x * x + y * y, X * X + Y * Y
    goal = necessary(hi)
    arcs = []
    near = []
    for a, b, q, r, d in records:
        if d < necessary(lo) or distance(a, x, X) ** 2 + distance(b, y, Y) ** 2 > r * r:
            continue
        near.append((a, b, q, r, d))
        if d < goal:
            continue
        left = (
            r * r - max(abs(a - x), abs(a - X)) ** 2 - max(abs(b - y), abs(b - Y)) ** 2
        )
        if left < 0:
            continue
        f, g = 9 * a * X, b * Y
        if not f * g:
            return [], near
        w = isqrt(left * (f + 25 * g) * U * U // (f * g))
        arcs.append((q - w, q + w))
    head = 0
    gaps = []
    for a, b in sorted(arcs):
        if a > head:
            gaps.append((head, min(END, a)))
        head = max(head, b)
        if head >= END:
            break
    if head < END:
        gaps.append((head, END))
    return gaps, near


def check(headers, min_step=1, collect=False, limit=2000000):
    records = [axis(k) for k in headers]
    counter = 0
    leaves = 0
    deepest = 0
    gaps = []

    def visit(x, X, y, Y, nodes, depth):
        nonlocal deepest, counter, leaves
        counter += 1
        require(counter <= limit, "too many nodes")
        deepest = max(depth, deepest)
        if excluded(x, y):
            leaves += 1
            return
        missing, local = arcs((x, X, y, Y), nodes)
        if not missing:
            leaves += 1
            return
        if max(X - x, Y - y) <= min_step:
            if not collect:
                raise ValueError(("uncovered amplitude box", x, X, y, Y, missing))
            for a, b in missing:
                if a < b:
                    gaps.append([x, X, y, Y, a, b])
            return
        m = (x + X) // 2
        n = (y + Y) // 2
        for l, h in ((x, m), (m, X)):
            for j, k in ((y, n), (n, Y)):
                if h > l and k > j:
                    visit(l, h, j, k, local, depth + 1)

    visit(0, MAX_XY, 0, MAX_XY, records, 0)
    return (counter, leaves, deepest), gaps
