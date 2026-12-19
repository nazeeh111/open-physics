"""Rational checks for two marginal tests, including an exact singular example.

Pairs (a,b) represent a+b*omega with omega^2+omega+1=0.
Throughout, matrices have integer entries in this representation
and the positive common scalar denominator is tracked separately.
"""

from fractions import Fraction as F
from itertools import product

ZERO = (0, 0)
SCALE = 10**22
STEPS = 1344


def require(check, reason):
    if not check:
        raise ValueError(reason)


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def times(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c - b * d


def conj(z):
    a, b = z
    return a - b, -b


def smul(n, z):
    return n * z[0], n * z[1]


def total(items):
    value = ZERO
    for z in items:
        value = add(value, z)
    return value


def matrix(n, fn):
    return [[fn(i, j) for j in range(n)] for i in range(n)]


def identity(n):
    return matrix(n, lambda i, j: (int(i == j), 0))


def adj(a):
    return matrix(len(a), lambda i, j: conj(a[j][i]))


def mul(a, b):
    n = len(a)
    return matrix(n, lambda i, j: total(times(a[i][k], b[k][j]) for k in range(n)))


def lin(*terms):
    return matrix(
        len(terms[0][1]), lambda i, j: total(smul(c, a[i][j]) for c, a in terms)
    )


def kron(a, b):
    k = len(b)
    return matrix(len(a) * k, lambda i, j: times(a[i // k][j // k], b[i % k][j % k]))


def trace(a):
    x, y = total(row[i] for i, row in enumerate(a))
    require(y == 0, "nonreal trace")
    return x


def bases(m, n):
    z = [matrix(m, lambda i, j, k=k: (m * int(i == j == k), 0)) for k in range(m)]
    powers = [(1, 0), (-1, 0)] if m == 2 else [(1, 0), (0, 1), (-1, -1)]
    x = [matrix(m, lambda i, j, k=k: powers[k * (i - j) % m]) for k in range(m)]
    for group in (z, x):
        require(lin(*[(1, p) for p in group]) == lin((m, identity(m))), "sum")
        for p in group:
            require(
                adj(p) == p and trace(p) == m and mul(p, p) == lin((m, p)),
                "rank-one projector",
            )
    for p, q in product(z, x):
        require(trace(mul(p, q)) == m, "basis overlap")
    require(m * n == 6, "dimensions")
    return z, x


def coefficients(a):
    """Elementary symmetric functions by the Newton identities."""
    n = len(a)
    powers = [0]
    elementary = [1]
    p = identity(n)
    for j in range(1, n + 1):
        p = mul(p, a)
        powers.append(trace(p))
        c = sum(
            (-1) ** (k - 1) * elementary[j - k] * powers[k] for k in range(1, j + 1)
        )
        q, r = divmod(c, j)
        require(not r, "nonintegral coefficient")
        elementary.append(q)
    return elementary


def entropy(a, d, positive):
    """Interval for entropy in nats with the exact zero multiplicity removed."""
    n = len(a)
    require(adj(a) == a and d == trace(a) > 0, "state check")
    e = coefficients(a)
    # det(t I + a) has nonnegative coefficients. No positive root is possible.
    require(all(x >= 0 for x in e), "negative eigenvalue")
    require(max(j for j, x in enumerate(e) if x) == positive, "wrong rank")
    # Power traces of d I - a by the characteristic polynomial.
    e = coefficients(lin((d, identity(n)), (-1, a)))
    signed = [(-1) ** (j - 1) * e[j] for j in range(1, n + 1)]
    traces = [n]
    den = 1
    lower = 0
    for j in range(1, STEPS + 2):
        t = sum(signed[k - 1] * traces[-k] for k in range(1, min(j - 1, n) + 1))
        if j <= n:
            t += j * signed[j - 1]
        den *= d
        if j > 1:
            lower += SCALE * (traces[-1] * d - t) // (den * (j - 1))
        traces = (traces + [t])[-n:]
    tail = F(traces[-1] - (n - positive) * den, den * (STEPS + 1))
    require(tail >= 0, "negative tail")
    return F(lower, SCALE), F(lower + STEPS, SCALE) + tail


def diag_entropy(nums):
    d = sum(nums)
    a = matrix(len(nums), lambda i, j: (nums[i] if i == j else 0, 0))
    return entropy(a, d, sum(x > 0 for x in nums))


def combine(*parts):
    lo = hi = F()
    for s, (a, b) in parts:
        lo += s * (a if s > 0 else b)
        hi += s * (b if s > 0 else a)
    return lo, hi


def display(name, bounds):
    lo, hi = bounds
    d = 10**10
    print(name, (lo * d) // 1, -((-hi * d) // 1), "in units of 10^-10 nats", flush=True)


def model(k):
    z, x = bases(2, 3)
    r, q = bases(3, 2)
    X = matrix(2, lambda i, j: (int(i != j), 0))
    Z = matrix(2, lambda i, j: (int(i == j) * (1 - 2 * i), 0))
    require(lin((1, x[0]), (-1, x[1])) == lin((2, X)), "X convention")
    require(lin((1, z[0]), (-1, z[1])) == lin((2, Z)), "Z convention")
    A = lin((5, identity(2)), (2, X), (2, Z))
    L, J = (lin((1, b[0]), (-1, b[2])) for b in (r, q))
    if k == 6:
        T = lin((100, identity(3)), (3, L), (3, J))
        den = 3000
        a = lin((1, kron(A, T)), (25, kron(X, L)), (25, kron(Z, J)))
        tau = lin((10, T))
    elif k == 4:
        f = [(25, 0), (25, 0), (1, 25)]
        B = matrix(3, lambda i, j: times(f[i], conj(f[j])))
        h = trace(B)
        require(h == 1851, "norm square")
        P = lin((h, identity(3)), (-1, B))
        require(mul(P, P) == lin((h, P)), "support")

        def centered(M):
            T = mul(P, M)
            return lin((2, mul(T, P)), (-trace(T), P))

        den = 960 * h * h
        a = lin(
            (48 * h, kron(A, P)), (5, kron(X, centered(L))), (5, kron(Z, centered(J)))
        )
        tau = lin((480 * h, P))
    else:
        raise ValueError("example index")
    return a, den, lin((den // 10, A)), tau, [(x, r), (z, q)]


def example(k):
    a, d, alpha, tau, pairs = model(k)
    require(
        alpha
        == matrix(2, lambda i, j: total(a[3 * i + t][3 * j + t] for t in range(3))),
        "partial A",
    )
    require(tau == matrix(3, lambda i, j: add(a[i][j], a[i + 3][j + 3])), "partial B")
    purity = F(trace(mul(tau, tau)), d * d)
    require(purity == (F(1, 2) if k == 4 else F(1, 3) + F(9, 2500)), "purity")
    require((purity <= F(27, 80)) == (k == 6), "purity threshold")
    quantum = combine(
        (1, entropy(alpha, d, 2)), (1, entropy(tau, d, k // 2)), (-1, entropy(a, d, k))
    )
    result = quantum
    display(f"Rank {k} quantum", quantum)
    for i, (am, bm) in enumerate(pairs):
        tab = [[trace(mul(a, kron(p, t))) for t in bm] for p in am]
        cells = tab[0] + tab[1]
        den = sum(cells)
        require(min(cells) > 0 and den == 6 * d, "measurement probabilities")
        rows = list(map(sum, tab))
        cols = list(map(sum, zip(*tab, strict=True)))
        mu = F(rows[0] - rows[1], den)
        require(mu == F(2, 5), "qubit mean")
        v = [F(s - t, s + t) for s, t in zip(*tab, strict=True)]
        prob = [F(s, den) for s in cols]
        require(len(set(v)) == 3, "three distinct means")
        expected = (
            ([3678, 3678, 3750], [3602, 3752, 3752])[i] if k == 4 else [109, 100, 91]
        )
        require(prob == [F(t, sum(expected)) for t in expected], "qutrit law")
        if i == 0:
            require(
                prob[0] * (v[0] - mu) == (F(1, 20) if k == 6 else F(126907, 6091024)),
                "paired covariance",
            )
        h2 = 3 * sum((x - F(1, 3)) ** 2 for x in prob)
        require((h2 <= F(1, 900)) == (k == 4) and h2 > 0, "qutrit threshold")
        require(
            (max(abs(x - F(1, 3)) for x in prob) <= F(1, 75)) == (k == 4),
            "simple threshold",
        )
        print(
            "probabilities", *prob, "conditional means", *v, "h squared", h2, flush=True
        )
        classical = combine(
            (1, diag_entropy(rows)), (1, diag_entropy(cols)), (-1, diag_entropy(cells))
        )
        require(classical[0] > 0, "each classical information is positive")
        display(f"Rank {k} setting {i + 1}", classical)
        result = combine((1, result), (-1, classical))
    display(f"Rank {k} gap", result)
    require(
        result[0] > 0 and result[1] - result[0] < F(1, 10**10),
        "strict positive narrow gap",
    )
    log2 = diag_entropy([1, 1])
    bits = result[0] / log2[1], result[1] / log2[0]
    lower = 28239794 if k == 6 else 47219856
    require(
        lower < 10**10 * bits[0] <= 10**10 * bits[1] < lower + 1,
        "printed interval in bits",
    )
    print("Gap in 10^-10 bits", bits[0] * 10**10 // 1, -((-bits[1] * 10**10) // 1))


if __name__ == "__main__":
    example(6)
    example(4)
