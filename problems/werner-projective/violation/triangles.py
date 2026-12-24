"""A second covering proof with triangles and a rational choice of rotation."""

from math import comb, isqrt

NANO = 10**9
G = 1 << 15
U = G * NANO
H = 523599000
# Largest admissible excess needed with a given upper bound on the squared amplitude.
SLICES = (
    (90000, 24500),
    (86000, 23500),
    (82000, 22600),
    (78000, 21600),
    (74000, 20900),
    (70000, 20400),
    (62000, 19500),
    (0, 18500),
)


def verify(cond, msg):
    if not cond:
        raise ArithmeticError(msg)


def chart(nums):
    x, y, z, r, d, *_ = nums
    verify(0 <= x < NANO and 0 <= y < NANO and abs(z) * 5 <= 3 * y, "chart orientation")
    a = isqrt(y * y + z * z)
    verify(a <= NANO and d in dict(SLICES).values(), "parameters")
    # Certified phase from the arctangent series. Work in nanoradians.
    angle = 0
    if y:
        angle = (
            sum(
                (-1) ** i
                * z ** (2 * i + 1)
                * (1 << 64)
                // ((2 * i + 1) * y ** (2 * i + 1))
                for i in range(40)
            )
            * NANO
            // (1 << 64)
        )
    verify(1 <= r <= 120000 and abs(angle) <= NANO, "chart extent")
    return (x * G, a * G, angle, (1000 * r - 4) * G, d)


def lower_cut(x, y):
    if 5 * (x * x + y * y) >= 2 * U * U:
        return True
    if 4 * (x * x + y * y) <= U * U:
        return False
    # Truncate r arctan r after degree 14. Use the squared binomial coefficients
    # in the independent two-angle constant term.
    a = (5 * x) ** 2
    b = (5 * y) ** 2
    v = (8 * U) ** 2
    z = 135135
    score = (x * x + y * y) * 5 * z * (v**7 // (4 * U**2))
    for m in range(1, 8):
        k = sum(comb(m, j) ** 2 * a**j * b ** (m - j) for j in range(m + 1))
        score += (-1) ** m * comb(2 * m, m) * k * v ** (7 - m) * (z // (2 * m - 1))
    return score * 5 >= z * v**7


def pieces(t):
    a, b, c = t

    def mid(a, b):
        return ((a[0] + b[0]) // 2, (a[1] + b[1]) // 2)

    p, q, r = mid(a, b), mid(b, c), mid(a, c)
    return ((a, p, r), (b, q, p), (c, r, q), (p, q, r))


def worst(s):
    for low, d in SLICES:
        if 250000 * s > (low - d) * U**2:
            return d
    raise ArithmeticError("band")


def verify_domain(data):
    v = list(map(chart, data))
    total = 0
    peak = 0

    def visit(T, near, depth):
        nonlocal peak, total
        verify(depth <= 28, "triangle depth")
        peak = max(peak, depth)
        total += 1
        verify(total <= 5_000_000, "triangle count")
        x = min(a[0] for a in T)
        y = min(a[1] for a in T)
        if lower_cut(x, y):
            return
        X = max(a[0] for a in T)
        Y = max(a[1] for a in T)
        opt = worst(max(a * a + b * b for a, b in T))
        arcs = []
        nxt = []
        for a, b, q, r, d in near:
            if a + r < x or a - r > X or b + r < y or b - r > Y:
                continue
            nxt.append((a, b, q, r, d))
            if d < opt:
                continue
            # Rotate the input by -num/den times the phase mismatch at all three vertices.
            num = 5 * b * Y
            den = 9 * a * X + 5 * num
            l = 9 * a * num * num
            m = b * (den - 5 * num) ** 2
            width = H * 4
            for i, j in T:
                diff = r * r - (a - i) ** 2 - (b - j) ** 2
                if diff < 0:
                    break
                k = l * i + m * j
                if k:
                    w = isqrt(diff * (den * NANO) ** 2 // k)
                    width = min(width, w)
            else:
                if q <= width and H - q <= width:
                    return
                arcs.append((q + width, q - width))
        target = H
        for end, begin in sorted(arcs, reverse=True):
            if end < target:
                break
            target = min(target, begin)
            if target <= 0:
                return
        verify(depth < 28, ("uncovered triangle", T, target))
        for k in pieces(T):
            visit(k, nxt, depth + 1)

    side = 64 * U // 100
    verify(side % (2**28) == 0, "exact midpoints")
    visit(((0, 0), (side, 0), (0, side)), v, 0)
    visit(((side, side), (side, 0), (0, side)), v, 0)
    return total, peak
