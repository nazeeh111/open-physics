"""Direct integer and fraction checks of the examples in Section 5.

Hermitian matrices have entries (a+b i sqrt(3))/scale.  Characteristic
polynomials and trace recurrences are over the integers. No matrix log,
root finder or floating-point operation is used.
"""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run the checks without -O or -OO.")

D = 10**20


def ceil(p, q):
    return -((-p) // q)


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - 3 * b * d, a * d + b * c)


def product(A, B):
    def dot(r, c):
        pairs = [mul(x, y) for x, y in zip(r, c)]
        return tuple(map(sum, zip(*pairs)))

    return [[dot(row, col) for col in zip(*B)] for row in A]


def trace(A):
    p, q = map(sum, zip(*(A[i][i] for i in range(len(A)))))
    assert q == 0
    return p


def moments(H, scale, N):
    """Traces of (s I-H)^j through degree N for the unscaled integer H."""
    d = len(H)
    assert trace(H) == scale
    assert all(H[i][j] == (H[j][i][0], -H[j][i][1]) for i in range(d) for j in range(d))
    M = [
        [(scale * (i == j) - a, -b) for j, (a, b) in enumerate(r)]
        for i, r in enumerate(H)
    ]
    tr = [d]
    f = [1]
    B = M
    for k in range(1, d + 1):
        tr.append(trace(B))
        u = -sum(f[j] * tr[k - j] for j in range(k))
        assert u % k == 0
        f.append(u // k)
        B = product(B, M)
    for j in range(d + 1, N + 1):
        tr.append(-sum(f[k] * tr[j - k] for k in range(1, d + 1)))
    return tr


def entropy(H, scale, lower, N):
    """Assume H/s is a density with minimum eigenvalue at least lower.
    S=Sum_{j>=1} tr rho (I-rho)^j/j, and the tail from N is at
    most dim(H)*(1-lower)^N/N by the geometric sum on each eigenvalue.
    """
    d = len(H)
    p = moments(H, scale, N)
    lo = 0
    h = scale
    for j in range(1, N):
        h *= scale
        num = scale * p[j] - p[j + 1]
        assert 0 <= num <= h
        lo += num * D // (j * h)
    e = d * (1 - lower) ** N / N
    return lo, lo + N - 1 + ceil(D * e.numerator, e.denominator)


def interval_g(t, n=95):
    """Deficit at square radius t."""
    assert 0 <= t < 1
    v = sum(t**j / (2 * j * (2 * j - 1)) for j in range(1, n))
    return v, v + t**n / (2 * n * (2 * n - 1) * (1 - t))


def calc():
    x = Q(3, 5)
    delta = Q(15, 1024)
    a = Q(9, 10)
    # Product and perturbation lower bound for the minimum eigenvalue.
    assert Q(18, 25) < Q(17, 20) ** 2
    assert (1 - Q(17, 20)) / 10 - 2 * (1 + a) / 512 > Q(3, 400)
    # Construct alpha, tau and the full joint density in the standard basis.
    alpha = [[8, 3], [3, 2]]  # denominator 10
    A = [[(v, 0) for v in row] for row in alpha]
    tau = [
        [1 + 3 * (i == j) + 3 * (i == j == 0) for j in range(3)] for i in range(3)
    ]  # 15
    B = [[(v, 0) for v in row] for row in tau]
    scale = 76800

    def entry(i, j):
        s, u = divmod(i, 3)
        t, v = divmod(j, 3)
        base = scale // 150 * alpha[s][t] * tau[u][v]
        # D=Q1-Q2 and E=R1-R2 in the standard basis
        d = (u == v) * [0, 1, -1][u]
        e = [0, 1, -1][(u - v) % 3]  # coefficient of i sqrt(3) / 3
        X = int(s != t)
        Z = (s == t) * (1 - 2 * s)
        return base + scale // 5120 * (10 * Z - 9 * X) * d, scale // 15360 * (
            10 * X - 9 * Z
        ) * e

    H = [[entry(i, j) for j in range(6)] for i in range(6)]
    # Check partial traces
    for i in range(6):
        for j in range(6):
            if i < 2 and j < 2:
                a0, b0 = map(sum, zip(*(H[3 * i + k][3 * j + k] for k in range(3))))
                assert (a0, b0) == (scale // 10 * alpha[i][j], 0)
            if i < 3 and j < 3:
                a0, b0 = map(sum, zip(*(H[3 * k + i][3 * k + j] for k in range(2))))
                assert (a0, b0) == (scale // 15 * tau[i][j], 0)
    U = [(2, 0), (-1, 1), (-1, -1)]  # twice the cubic roots of unity
    # Check p_i and both conditional X,Z means after Q and R.
    prob = [Q(7, 15), Q(4, 15), Q(4, 15)]
    sh = [0, delta, -delta]
    for r in (0, 1):
        for k in range(3):

            def alg(s, t):
                if not r:
                    return Q(H[3 * s + k][3 * t + k][0], scale)
                return Q(
                    sum(
                        mul(H[3 * s + u][3 * t + v], U[(k * (v - u)) % 3])[0]
                        for u in range(3)
                        for v in range(3)
                    ),
                    6 * scale,
                )

            p = alg(0, 0) + alg(1, 1)
            meanX = (alg(0, 1) + alg(1, 0)) / p
            meanZ = (alg(0, 0) - alg(1, 1)) / p
            assert prob[k] == p
            assert (meanX, meanZ) == (
                (x - a * sh[k], x + sh[k]) if not r else (x + sh[k], x - a * sh[k])
            )
    # The displayed derivatives and relative gap test.
    S = Q(723, 1000)
    assert 2 * x * x + 2 * x * (1 - a) * delta + (1 + a * a) * delta**2 <= S
    assert x - delta >= Q(117, 200) and x * (1 - a) + (1 + a * a) * delta <= Q(9, 100)
    M = sum(S**j / (2 * j + 1) for j in range(8)) + S**8 / (17 * (1 - S))
    assert M < Q(149, 100)
    assert (1 + a * a) * (Q(149, 100) - 1 / (1 - Q(117, 200) ** 2)) + Q(9, 100) ** 2 / (
        1 - S
    ) < 0
    expected = Q(16, 15) * (1 + a * a) * delta**2 / 2000
    assert expected == Q(543, 2621440000)
    # Direct three entropies plus the two matched classical informations
    A0, A1 = entropy(A, 10, Q(3, 40), 512)
    B0, B1 = entropy(B, 15, Q(1, 5), 256)
    H0, H1 = entropy(H, scale, Q(3, 400), 3072)
    f0, f1 = interval_g(x * x)
    a0, a1 = interval_g((x - delta) ** 2)
    b0, b1 = interval_g((x + delta) ** 2)
    I0, I1 = Q(4, 15) * (a0 + b0 - 2 * f1), Q(4, 15) * (a1 + b1 - 2 * f0)
    l = Q(A0 + B0 - H1, D) - 2 * I1
    r = Q(A1 + B1 - H0, D) - 2 * I0
    assert 1442485 < l * 10**10 <= r * 10**10 < 1442486
    assert expected < l <= r and r - l < Q(1, 10**11)
    print(
        "2x3 gap in nats multiplied by 10^10 lies between",
        l * 10**10 // 1,
        -(-r * 10**10 // 1),
    )
    # The dimension-four record. Eigenvalues, probabilities and entropy
    # formula for a direct sum are given in the manuscript.
    q = Q(37, 50)
    assert q == Q(7, 10) ** 2 + Q(1, 2) ** 2 < 1 and 2 * x * x == Q(18, 25)
    assert 1 + q / 3 + q**2 / 5 + q**3 / 7 + q**4 / (9 * (1 - q)) < Q(31, 20)
    assert Q(1, 64) - Q(31, 2000) == Q(1, 8000)
    pairs = [(Q(49, 100), 1), (Q(1, 4), 1), (x * x, -2), (q, -1), (2 * x * x, 1)]
    low = high = 0
    for t, c in pairs:
        a0, a1 = interval_g(t, 160)
        low += min(c * a0, c * a1)
        high += max(c * a0, c * a1)
    assert 8692646 < low * 10**10 <= high * 10**10 < 8692647
    assert Q(1, 8000) < low <= high and high - low < Q(1, 10**20)
    print(
        "2x4 excess in nats multiplied by 10^10 lies between",
        low * 10**10 // 1,
        -(-high * 10**10 // 1),
    )


if __name__ == "__main__":
    calc()
