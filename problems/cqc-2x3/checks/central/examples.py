"""Rational checks on the rank-four example, its white noise version and a control.

Pairs (a,b) represent a+b*omega with omega^2+omega+1=0.
Throughout, matrices have integer entries in this representation
and the positive common scalar denominator is tracked separately.
"""

from fractions import Fraction as F
from itertools import product

ZERO = (0, 0)
SCALE = 10**22
STEPS = 1500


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


def rank(a):
    # Newton's identities. A is positive by its construction.
    n = len(a)
    powers = [0]
    p = identity(n)
    elementary = [1]
    for j in range(1, n + 1):
        p = mul(p, a)
        powers.append(trace(p))
        c = sum(
            (-1) ** (k - 1) * elementary[j - k] * powers[k] for k in range(1, j + 1)
        )
        q, r = divmod(c, j)
        require(not r and q >= 0, "elementary symmetric function")
        elementary.append(q)
    return max(i for i, x in enumerate(elementary) if x)


def entropy(a, d, positive):
    # After k terms the tail is bounded by the sum of (1-lambda)^(k+1)/(k+1)
    # over the positive eigenvalues. Remove the exact zero modes first.
    n = len(a)
    require(adj(a) == a and trace(a) == d and rank(a) == positive, "state check")
    k = lin((d, identity(n)), (-1, a))
    old = n
    power = identity(n)
    den = 1
    lower = 0
    for j in range(1, STEPS + 2):
        power = mul(power, k)
        t = trace(power)
        den *= d
        if j > 1:
            lower += (SCALE * (old * d - t)) // (den * (j - 1))
        old = t
    tail = F(old - (n - positive) * den, den * (STEPS + 1))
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


def example(noise):
    z, x = bases(2, 3)
    q, r = bases(3, 2)
    raw = lin(
        (3, kron(x[0], r[0])),
        (2, kron(x[1], r[1])),
        (3, kron(z[0], q[0])),
        (2, kron(z[1], q[1])),
    )
    # raw/60 is the four-term mixture. noise is an integer percentage.
    require(0 <= noise < 100, "noise weight")
    a = lin((100 - noise, raw), (10 * noise, identity(6)))
    d = 6000
    alpha = matrix(2, lambda i, j: total(a[3 * i + k][3 * j + k] for k in range(3)))
    tau = matrix(3, lambda i, j: add(a[i][j], a[3 + i][3 + j]))
    k = 6 if noise else 4
    iq = combine(
        (1, entropy(alpha, d, 2)), (1, entropy(tau, d, 3)), (-1, entropy(a, d, k))
    )
    result = iq
    cost = F()
    for am, bm in [(x, r), (z, q)]:
        tab = [[trace(mul(a, kron(p, t))) for t in bm] for p in am]
        cells = tab[0] + tab[1]
        den = sum(cells)
        require(min(cells) >= 0 and den == 6 * d, "measurement probabilities")
        rows = list(map(sum, tab))
        cols = list(map(sum, zip(*tab, strict=True)))
        mu = F(rows[0] - rows[1], den)
        require(mu == F(100 - noise, 1000), "mean")
        values = [F(t - u, t + u) for t, u in zip(*tab, strict=True)]
        if not noise:
            require(values == [F(9, 14), -F(6, 11), 0], "conditional means")
            require(
                [F(t, den) for t in cols] == [F(7, 15), F(11, 30), F(1, 6)], "columns"
            )
        var = sum(F(t, den) * (v - mu) ** 2 for t, v in zip(cols, values, strict=True))
        cost += mu**2 * var / 2000
        require(max(abs(v - mu) for v in values) > F(1, 10), "large displacement")
        result = combine(
            (1, result),
            (-1, diag_entropy(rows)),
            (-1, diag_entropy(cols)),
            (1, diag_entropy(cells)),
        )
    require(result[0] > cost > 0, "strict information gap")
    lower = 1269479625 if noise == 0 else 597587406
    require(
        lower < result[0] * 10**10 <= result[1] * 10**10 < lower + 1,
        "printed entropy interval",
    )
    display(f"rank {k}", result)


def control():
    # At t=1/10 in dimension 2 by 4 the exact gap is 2g(t)-g(sqrt(2)t).
    def g2(v):
        s = sum(v**n / (2 * n * (2 * n - 1)) for n in range(1, 21))
        return s, s + v**21 / (1 - v)

    gap = combine((2, g2(F(1, 100))), (-1, g2(F(2, 100))))
    require(gap[1] < 0, "four-dimensional record")
    display("2 x 4 control", gap)


if __name__ == "__main__":
    control()
    example(0)
    example(10)
