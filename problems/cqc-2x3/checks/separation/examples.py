"""Rational verification of the states and the entropy intervals.

An integer pair (a,b) means a+b*omega with omega^2+omega+1=0.
All denominators of matrices and of probability arrays are explicit.
"""

from fractions import Fraction as F
from itertools import pairwise, product
from math import comb


def require(test, msg):
    if not test:
        raise ValueError(msg)


def block(d, f):
    return [[f(i, j) for j in range(d)] for i in range(d)]


def addrow(row):
    a, b = 0, 0
    for c, d in row:
        a += c
        b += d
    return a, b


def scale(n, x):
    return n * x[0], n * x[1]


def prod(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def star(x):
    a, b = x
    return a - b, -b


def lin(*terms):
    return block(
        len(terms[0][1]), lambda i, j: addrow(scale(c, x[i][j]) for c, x in terms)
    )


def mul(x, y):
    return block(
        len(x), lambda i, j: addrow(prod(x[i][k], y[k][j]) for k in range(len(x)))
    )


def tensor(x, y):
    h = len(y)
    return block(len(x) * h, lambda i, j: prod(x[i // h][j // h], y[i % h][j % h]))


def identity(d):
    return block(d, lambda i, j: (int(i == j), 0))


def tr(a):
    x, y = addrow(a[i][i] for i in range(len(a)))
    require(y == 0, "nonreal trace")
    return x


def herm(a):
    return a == block(len(a), lambda i, j: star(a[j][i]))


def pair(d):
    ph = [(1, 0), (-1, 0)] if d == 2 else [(1, 0), (0, 1), (-1, -1)]
    q = [block(d, lambda i, j, l=l: (int(i == j == l) * d, 0)) for l in range(d)]
    r = [block(d, lambda i, j, l=l: ph[((i - j) * l) % d]) for l in range(d)]
    for family in q, r:
        require(lin(*[(1, m) for m in family]) == lin((d, identity(d))), "resolution")
        for x, y in product(family, repeat=2):
            require(herm(x) and tr(x) == d, "ray")
            require(mul(x, y) == lin((d if x is y else 0, x)), "orthogonality")
    for x, y in product(q, r):
        require(tr(mul(x, y)) == d, "unbiasedness")
    return q, r


def outer(v, w):
    return block(3, lambda i, j: (v[i] * w[j], 0))


def example(h):
    require(h in (0, 1), "parameter")
    v, w, b = (2, 1, -2), (1, 0, 1), (1, -4, -1)
    p, q, k = lin((2, outer(v, v))), lin((9, outer(w, w))), outer(b, b)
    require(lin((1, p), (1, q), (1, k)) == lin((18, identity(3))), "spectral basis")
    for l in p, q, k:
        require(herm(l) and tr(l) == 18 and mul(l, l) == lin((18, l)), "projectors")
    sym = lin((1, outer(v, w)), (1, outer(w, v)))
    skew = block(3, lambda i, j: scale(v[i] * w[j] - v[j] * w[i], (1, 2)))
    off = lin((1, outer(w, b)), (1, outer(b, w)))
    n = 10**7
    d = n + 3 * h
    tau = lin((7 * 10**6, p), (3 * 10**6, q), (3 * h, k))
    # tau is divided by 18d. Both increments have the same denominator.
    nx = lin(
        (n // 40, p), (-n // 40, q), (18 * n // 250, skew), (h * 18 * n // 200000, off)
    )
    nz = lin((18 * n // 90, sym), (18 * n // 300, skew))
    X = block(2, lambda i, j: (int(i != j), 0))
    Z = block(2, lambda i, j: (int(i == j) * (1 - 2 * i), 0))
    alpha = lin((5, identity(2)), (2, X), (2, Z))
    rho = lin((1, tensor(alpha, tau)), (5, tensor(X, nx)), (5, tensor(Z, nz)))
    den = 180 * d
    require(
        block(2, lambda i, j: addrow(rho[3 * i + l][3 * j + l] for l in range(3)))
        == lin((18 * d, alpha)),
        "qubit marginal",
    )
    require(
        block(3, lambda i, j: addrow(rho[3 * l + i][3 * l + j] for l in range(2)))
        == lin((10, tau)),
        "qutrit marginal",
    )
    return rho, den, alpha, tau


def charpoly(a, d, r):
    require(herm(a) and tr(a) == d and d > 0, "Hermitian trace one")
    y = identity(len(a))
    c = [1]
    s = [0]
    for n in range(1, len(a) + 1):
        y = mul(y, a)
        s.append(tr(y))
        q, h = divmod(-sum(c[n - k] * s[k] for k in range(1, n + 1)), n)
        require(h == 0, "Newton division")
        c.append(q)
    require(all((-1) ** i * x >= 0 for i, x in enumerate(c)), "positivity")
    require(c[r] != 0 and not any(c[r + 1 :]), "exact rank")
    return [a * d ** (r - i) for i, a in enumerate(c[: r + 1])]


def sign_changes(c):
    a = [x > 0 for x in c if x != 0]
    return sum(x != y for x, y in pairwise(a))


def bounds(a, d, r):
    # Number of eigenvalues strictly above m/n by Descartes' rule for
    # a polynomial with only real roots, after shifting the origin.
    c = charpoly(a, d, r)

    def above(m, n):
        return sign_changes(
            [
                sum(
                    c[i] * comb(r - i, r - k) * m ** (k - i) * n**i
                    for i in range(k + 1)
                )
                for k in range(r + 1)
            ]
        )

    out = []
    for j in range(1, r + 1):
        m, n = 0, 1
        for _ in range(74):
            n *= 2
            m *= 2
            m += int(above(m + 1, n) >= j)
        require(
            m > 0 and above(m, n) >= j and above(m + 1, n) < j, "isolating interval"
        )
        out.append((F(m, n), F(m + 1, n)))
    return out


def series(x):
    require(1 <= x <= 2, "argument reduction")
    a = (x - 1) / (x + 1)
    v = F()
    for i in reversed(range(24)):
        v = v * a * a + F(2, 2 * i + 1)
    v *= a
    return v, v + 2 * a**49 / (49 * (1 - a * a))


LOG2 = series(F(2))


def neglog2(x):
    n = 0
    require(0 < x <= 1, "logarithm domain")
    while x < 1:
        n += 1
        x *= 2
    l, h = series(x)
    return n - h / LOG2[0], n - l / LOG2[1]


def entropy(intervals):
    lower = upper = 0
    grid = 10**21
    for a, b in intervals:
        require(0 < a <= b <= 1, "eigenvalue interval")
        lower += int(a * neglog2(b)[0] * grid // 1)
        upper += int(-((-b * neglog2(a)[1] * grid) // 1))
    return F(lower, grid), F(upper, grid)


def add(*terms):
    lo, hi = F(), F()
    for s, (a, b) in terms:
        lo += min(s * a, s * b)
        hi += max(s * a, s * b)
    return lo, hi


def measured(rho, d, p, q):
    table = [[tr(mul(rho, tensor(a, b))) for b in q] for a in p]
    v = list(map(sum, table))
    t = list(map(sum, zip(*table)))
    u = [entry for row in table for entry in row]
    require(sum(u) == 6 * d and min(u) >= 0, "joint law")

    def ent(nums):
        return entropy((F(x, 6 * d), F(x, 6 * d)) for x in nums if x)

    z = [F(a - b, a + b) for a, b in zip(*table) if a + b]
    require(len(set(z)) == 3, "three separate conditional means")
    require(5 * (v[0] - v[1]) == 2 * sum(u), "qubit bias")
    require(
        max(t) * 10 < 7 * sum(t)
        and max(abs(3 * t0 - sum(t)) * 25 > sum(t) for t0 in t),
        "probability controls",
    )
    return add((1, ent(v)), (1, ent(t)), (-1, ent(u)))


def show(label, interval):
    m, n = interval
    unit = 10**12
    print(
        label,
        int((unit * m) // 1),
        int(-((-unit * n) // 1)),
        "in trillionths of a bit",
        flush=True,
    )


def verify(h):
    z, x = pair(2)
    q, r = pair(3)
    rho, d, alpha, tau = example(h)
    sb = bounds(tau, d // 10, 2 + h)
    se = bounds(rho, d, 4 + 2 * h)
    sa = bounds(alpha, 10, 2)
    qmi = add((1, entropy(sa)), (1, entropy(sb)), (-1, entropy(se)))
    ix = measured(rho, d, x, r)
    iz = measured(rho, d, z, q)
    gap = add((1, qmi), (-1, ix), (-1, iz))
    print("rank", 4 + 2 * h, "parameter", h, flush=True)
    for label, u in zip(("quantum", "X/R", "Z/Q", "gap"), (qmi, ix, iz, gap)):
        shown = (
            (18292192531, 2358919166, 7381534237, 8551739128),
            (18292270465, 2362997744, 7381531754, 8547740967),
        )[h]
        x = shown[("quantum", "X/R", "Z/Q", "gap").index(label)]
        require(F(x, 10**12) < u[0] <= u[1] < F(x + 1, 10**12), "reported interval")
        show(label, u)
    require(gap[0] > 0 and min(ix[0], iz[0]) > 0, "strict gap")
    return gap


if __name__ == "__main__":
    verify(0)
    verify(1)
