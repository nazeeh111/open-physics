"""Second continuum reduction with a separate mesh and residual network."""

from math import ceil

from alternate import (
    PI,
    TR,
    N,
    P,
    Q,
    S,
    U,
    cc,
    check,
    comb,
    dot,
    factorial,
    roots,
    tests,
)

BASE = [0, 9, 37, 79, 128, 177, 219, 247, 256]
POINTS = [Q(i, 256) for i in BASE]


def Bernstein(q, x):
    return [comb(q, j) * x**j * (1 - x) ** (q - j) for j in range(q + 1)]


def inverse(A):
    n = len(A)
    B = [a + [Q(i == j) for j in range(n)] for i, a in enumerate(A)]
    for i, row in enumerate(B):
        c = row[i]
        check(c != 0)
        row[:] = [x / c for x in row]
        for j, s in enumerate(B):
            if i == j:
                continue
            c = s[i]
            s[:] = [a - c * b for a, b in zip(s, row)]
    return [row[n:] for row in B]


def coefficients():
    mat = inverse([Bernstein(8, x) for x in POINTS])
    check(all(sum(row) == 1 for row in mat))
    check(max(sum(map(abs, b)) for b in mat) < 256)
    # Bernstein enclosures after subdivision, via repeated control averaging.
    poly = [Q(1)]
    for j, x in enumerate(POINTS):
        poly = [
            (-x * (j + 1 - i) * a + (1 - x) * i * b) / (j + 1)
            for i, (a, b) in enumerate(zip(poly + [0], [0] + poly))
        ]
    todo = [([poly] + list(map(list, zip(*mat))), 5)]
    while todo:
        rows, dep = todo.pop()
        if dep:
            left = []
            right = []
            for c in rows:
                p = []
                q = []
                while c:
                    p.append(c[0])
                    q.append(c[-1])
                    c = [(u + v) / 2 for u, v in zip(c, c[1:])]
                left.append(p)
                right.append(q[::-1])
            todo.extend([(left, dep - 1), (right, dep - 1)])
        else:
            check(max(map(abs, rows[0])) < Q(1, 48000))
            check(all(sum(map(abs, b)) < 3 for b in zip(*rows[1:])))
    return mat


def unit(x):
    return x.numerator * N // x.denominator


def start(out):
    print(unit(Q(PI, 2 * S)), file=out)
    for rows in (TR, coefficients(), [POINTS]):
        for row in rows:
            print(*(unit(x) for x in row), file=out)


def conv(u, v):
    return [dot(u[: k + 1], v[: k + 1][::-1]) for k in range(len(u))]


def rates(t, fields, nu, dv):
    # Absolute Taylor coefficients of exp(i k theta), expanded as powers.
    c = t["h"]
    p = [
        sum(abs(a) * (2 * j + 1) ** l for j, a in enumerate(c)) * Q(1, U * factorial(l))
        for l in range(10)
    ]
    lengths = p[:]
    lengths[0] += P / 2
    powers = [[Q(1)] + [Q(0)] * 9]
    for k in range(9):
        powers.append(conv(powers[-1], [Q(0)] + p[1:]))
    b = []
    for w in range(0, 14, 2):
        osc = [
            sum(x * w**j / factorial(j) for j, x in enumerate(row))
            for row in zip(*powers)
        ]
        b.append(conv(osc, lengths))
    size = lengths[0]
    vy = [size * (size * w) ** 9 / factorial(9) for w in range(0, 14, 2)]
    u = [[dot(list(map(abs, row)), v) for v in zip(*b)] for row in TR]
    v = [dot(list(map(abs, row)), vy) for row in TR]
    a = q = Q(0)
    for r, F in enumerate(fields):
        z = [Q(r**k, factorial(k)) for k in range(10)]
        for j, t0 in enumerate(F):
            j += 6 * (r % 2)
            a += (abs(t0) + Q(1, 10**14)) * dot(z, u[j][::-1])
            q += (abs(t0) + Q(1, 10**14)) * v[j]

    def remainder(x, y):
        H = (P / (2 * nu)) ** 9 * x
        G = dv**9 * y
        return ceil((max(H, G) + 3 * min(H, G)) * N / 48000)

    return max(1, remainder(max(y[-1] for y in u), max(v))), max(1, remainder(a, q))


def axis(t, extra):
    w = t["w"] + 1 + extra
    inner = [Q(i, w) for i in range(1, w)]
    knots = (
        [Q(0), Q(1, 2000), Q(1, 500), Q(1, 100), Q(1, 25)]
        + inner
        + [Q(49, 50), Q(999, 1000), Q(1)]
    )
    check(all(b > a for a, b in zip(knots, knots[1:])))
    weights = [Q(0)] * (8 * (len(knots) - 1) + 1)
    for k, (a, b) in enumerate(zip(knots, knots[1:])):
        for j in range(9):
            weights[8 * k + j] += (b - a) / 9
    check(sum(weights) == 1)
    return knots, weights


def emit(idx, t, out, extra=0):
    s = t["s"]
    check(s in (3, 5))
    g0, beta, g, gamma = [Q(t[j], U) for j in ("g0", "beta", "g", "gamma")]
    check(0 < g0 < 4 and 0 < g < 4 and abs(beta) < 2 and abs(gamma) < 2)
    E = tests(s, tuple(map(tuple, t["E"])), g0, g)
    R, Y, V, F = roots(t["h"], s, beta, gamma)
    nu = t["x"] + 1 + extra
    knots, weights = axis(t, extra)
    width = max(b - a for a, b in zip(knots, knots[1:]))
    err, loss = rates(t, F, nu, width)
    print(idx, s, nu, len(knots) - 1, err, loss, file=out)
    print(*(unit(x) for x in knots), file=out)
    print(*(unit(x) for x in weights), file=out)
    for view in (0, 1):
        for p in (0, 1):
            if not view:
                a, b = 1, 1
            elif p and s == 3:
                a, b = -1, 1
            else:
                a, b = 1, -1
            for row, r in zip(E[2 * p], E[2 * p + 1]):
                print(*(unit(a * x + b * y) for x, y in zip(row, r)), file=out)
    den = nu * 512
    h = t["h"]
    for k in range(nu):
        for n in BASE:

            def cos(m):
                return cc(((k * 256 + n) * m) % (2 * den), den)

            # A unit radius must include both the cosine errors and this floor.
            num = N * sum(c * cos(2 * j + 1) for j, c in enumerate(h))
            level, rem = divmod(num, U * S)
            check(rem + 1100 * N * U <= U * S)
            print(level, file=out)
            for p in (0, 1):
                for j in range(6):
                    z = sum(F[r][j] * Q(cos(r), S) for r in range(p, len(F), 2))
                    check(abs(z) < 12)
                    print(unit(z), ceil(N * Q(2, 10**14)), file=out)
    return R, Y, V, nu, err, loss
