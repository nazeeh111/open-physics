"""Exact checks for one marginal law and the ratio of two conditional deviations.

Pairs (a,b) represent a+b*omega with omega^2+omega+1=0.
Throughout, matrices have integer entries in this representation
and the positive common scalar denominator is tracked separately.
"""

from fractions import Fraction as F
from itertools import product

ZERO = (0, 0)
SCALE = 10**22
STEPS = 1600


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
    J = lin((1, q[0]), (-1, q[2]))  # three times the contrast
    if k == 6:
        den = 6 * 10**6
        tau = lin(
            (1, matrix(3, lambda i, j: ((3 - i) * 10**6 if i == j else 0, 0))), (2, J)
        )
        nx = lin(
            (den // 240, lin((2, r[0]), (-1, r[1]), (-1, r[2]))),
            (den // 1500, lin((1, q[0]), (-3, q[1]), (2, q[2]))),
        )
        nz = lin(
            (den // 375, lin((3, q[0]), (-1, q[1]), (-2, q[2]))),
            (den // 1500, lin((-2, r[0]), (-1, r[1]), (3, r[2]))),
        )
    elif k in (4, 5):
        f = [(1, 0), (2, 2), (0, -2)]
        P = lin((9, identity(3)), (-1, matrix(3, lambda i, j: times(f[i], conj(f[j])))))
        require(mul(P, P) == lin((9, P)) and trace(P) == 18, "plane")
        L = lin((1, r[1]), (-1, r[2]))
        J = mul(mul(P, J), P)
        L = mul(mul(P, L), P)
        require(trace(J) == trace(L) == 0, "traceless contrasts")
        den = 243 * 10**6
        tau = lin((13500000, P), (3 if k == 4 else 75000, J))
        nx = lin((100000, L), (20000 if k == 4 else 40, J))
        nz = lin((50000, J), (20000, L))
    else:
        raise ValueError("example index")
    a = lin((1, kron(A, tau)), (5, kron(X, nx)), (5, kron(Z, nz)))
    return a, 10 * den, lin((den, A)), lin((10, tau)), [(x, r), (z, q)]


def example(k):
    rank = 6 if k == 6 else 4
    a, d, alpha, tau, pairs = model(k)
    require(
        alpha
        == matrix(2, lambda i, j: total(a[3 * i + t][3 * j + t] for t in range(3))),
        "partial A",
    )
    require(tau == matrix(3, lambda i, j: add(a[i][j], a[i + 3][j + 3])), "partial B")
    purity = F(trace(mul(tau, tau)), d * d)
    expected = {6: F(7, 18) + F(2, 10**12), 4: F(1, 2) + F(6, 10**12), 5: F(403, 800)}
    require(purity == expected[k] and purity > F(27, 80), "purity")
    quantum = combine(
        (1, entropy(alpha, d, 2)),
        (1, entropy(tau, d, rank // 2)),
        (-1, entropy(a, d, rank)),
    )
    result = quantum
    display(f"Example {k}, rank {rank}, quantum", quantum)
    print("purity", purity, flush=True)
    variances = {}
    for i, (am, bm) in enumerate(
        pairs + [(pairs[0][0], pairs[1][1]), (pairs[1][0], pairs[0][1])]
    ):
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
        if i < 2:
            require(len(set(v)) == 3, "three distinct means")
        variances[i] = sum(w * (y - mu) ** 2 for y, w in zip(v, prob, strict=True))
        require(variances[i] > 0, "varying mean")
        print(
            i,
            "law",
            *prob,
            "conditional means",
            *v,
            "variance",
            variances[i],
            flush=True,
        )
        if i == 1:
            eps = F(1, 40) if k == 5 else F(1, 10**6)
            require(prob == [F(1, 3) + eps, F(1, 3), F(1, 3) - eps], "Q law")
            minq = min(prob)
        elif i == 0:
            require(3 * sum((u - F(1, 3)) ** 2 for u in prob) > F(1, 900), "other law")
        if i < 2:
            classical = combine(
                (1, diag_entropy(rows)),
                (1, diag_entropy(cols)),
                (-1, diag_entropy(cells)),
            )
            require(classical[0] > 0, "mutual information")
            result = combine((1, result), (-1, classical))
    rat = variances[2] / variances[0]
    print("ratio squared", rat, "cut", minq / 360**2)
    require((rat <= minq / 360**2) == (k == 5), "ratio cutoff")
    if k == 5:
        require(
            rat == F(318, 248594137) and minq / 360**2 == F(37, 15552000),
            "reported ratio",
        )
    display(f"Example {k} gap", result)
    require(
        result[0] > 0 and result[1] - result[0] < F(1, 10**10), "positive narrow gap"
    )
    log2 = diag_entropy([1, 1])
    bits = result[0] / log2[1], result[1] / log2[0]
    lower = {6: 10247540, 4: 60833645, 5: 55910646}[k]
    require(lower < 10**10 * bits[0] <= 10**10 * bits[1] < lower + 1, "reported bits")
    print(
        "Gap in 10^-10 bits",
        bits[0] * 10**10 // 1,
        -((-bits[1] * 10**10) // 1),
        flush=True,
    )


if __name__ == "__main__":
    for example_id in (6, 4, 5):
        example(example_id)
