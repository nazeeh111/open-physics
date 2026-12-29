"""Fourth moments and pure entropy. Run with python3.13 -OB -Werror clifford.py, NumPy >=2."""

from functools import reduce
from itertools import product
from math import log, pi, sqrt

import numpy as np

L, A = log(2), log(3)


def close(a, b, name):
    if not np.allclose(a, b, atol=2e-11, rtol=2e-11):
        raise AssertionError((name, np.max(abs(a - b))))


def bound(a, b, name):
    if not np.all(a <= b + 2e-11):
        raise AssertionError((name, np.max(a - b)))


def fourth(x):
    y = x.conj().T @ x
    return np.vdot(y, y).real / len(x)


def entropy(x):
    p = np.linalg.svd(x, compute_uv=False) ** 2 / len(x)
    close(p.sum(), 1, "Schmidt normalization")
    p = p[p > 0]
    return -p @ np.log2(p)


def generators(n, copies):
    # Jordan-Wigner strings restart in every block.
    x = np.array([[0, 1], [1, 0]])
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    out = []
    for b in range(copies):
        for j in range(n):
            for axis in (x, y):
                left = [np.eye(2 ** (n * b))] + [z] * j
                right = np.eye(2 ** (n * (copies - b) - j - 1))
                out.append(reduce(np.kron, [*left, axis, right]))
    return np.array(out).reshape(copies, 2 * n, 2 ** (n * copies), -1)


def constant(s):
    return 8 * s**2 / (6 * s - 1 - s**2)


def sharp(a):
    # Local order 00, 01, 10, 11. Transpose the second bit and multiply
    # each off-diagonal entry by i.
    pt = a.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
    return pt * np.where(np.eye(4, dtype=bool), 1, 1j)


def local(s):
    t = sqrt(s)
    u = (s - 1) / (2 * t)
    c = sqrt(1 - u * u)
    q = np.array([[1, 0, 0, t], [0, t, t, 0], [0, t, t, 0], [t, 0, 0, s]])
    r = np.array([[1, 0, 0, 1j * u], [0, c, 0, 0], [0, 0, c, 0], [-1j * u, 0, 0, 1]])
    m = sharp(q)
    bound(1 - 1 / sqrt(3), np.linalg.eigvalsh(r)[0], "positive weight")
    close(
        m.conj().T @ np.linalg.solve(r, m), constant(s) * r.conj(), "weighted identity"
    )
    for w in (r, r.conj()):
        close(sharp(w).conj().T @ sharp(w), np.eye(4), "unitary after transpose")
    return q, m, r


def quadratic(sign, p, x, factors):
    # Apply one 4-by-4 matrix per pair of bits without storing the full operator.
    k = len(factors)
    v = sign * np.outer(p, x)
    y = v.reshape((2,) * (2 * k))
    for j, a in enumerate(factors):
        pair = (j, k + j)
        z = np.moveaxis(y, pair, (0, 1))
        z = (a @ z.reshape(4, -1)).reshape(z.shape)
        y = np.moveaxis(z, (0, 1), pair)
    return np.vdot(v, y)


def transfer(x, words, bits, sign, s):
    # Form the damped operator by ordinary matrix addition and multiplication.
    y = np.einsum("a,aij->ij", x * np.exp(bits @ np.log(s) / 4), words)
    actual = fourth(y)
    q, m, r = map(np.array, zip(*(local(v) for v in s)))
    p = sign.diagonal() * x.conj()
    close(actual, quadratic(sign, p, x, q), "ordered word signs")
    close(actual, quadratic(sign, p, x.conj(), m), "partial transpose phases")
    factors = []
    for w in (r, r.conj()):
        value = quadratic(sign, p, x.conj(), w)
        close(value, quadratic(sign, p, x, list(map(sharp, w))), "weight phases")
        close(value, value.real, "Hermitian weight")
        bound(abs(value), 1, "product compression")
        factors.append(value.real)
    bound(actual**2, np.prod(constant(s)) * np.prod(factors), "weighted Cauchy")
    bound(actual, sqrt(np.prod(constant(s))), "fourth moment")


def field(z):
    inner = np.log(4 / (3 - np.cosh(np.minimum(abs(z), A))))
    return np.where(abs(z) <= A, inner, abs(z))


def gaussian(v, bits):
    # Integrate the linear tilts separately on each block. The rates may
    # differ in magnitude and sign, including zero padding.
    copies, m = v.shape
    u = np.einsum("abi,bi->ab", 1 - 2 * bits.reshape(-1, copies, m), v)
    power = L * (u**2 - m) / 8
    nodes, weights = np.polynomial.hermite.hermgauss(32)
    # Factor 1 averages the map directly. Factor 2 averages the squared
    # Hilbert-Schmidt norm on the dual side, halving the log norm bound.
    for factor in (1, 2):
        tilt = sqrt(factor * L / 2) * np.outer(nodes, u.ravel())
        average = (weights @ np.exp(tilt - factor * L * m / 8)) / sqrt(pi)
        close(average.reshape(u.shape), np.exp(factor * power), "Gaussian square")

    # Verify the pointwise convexity bound before integrating its three
    # Gaussian majorants. Omit zero weights before dividing by v_i^2.
    y = np.linspace(-12, 12, 1201)[:, None]
    b = (2 * L - A) / A
    for row in v:
        r = abs(row[row != 0])
        for factor in (1, 2):
            z = 4 * sqrt(L / factor) * r * y
            h = factor * (field(z) - L - z**2 / (4 * L)) / 8
            outer = abs(y) - sqrt(factor * L) / (2 * r)
            envelope = np.where(abs(z) <= A, -((b * y) ** 2) / 2, -(outer**2) / 2)
            bound(h / r**2, envelope, "three Gaussian bounds")
            bound(np.exp(h.sum(axis=1)), np.exp(envelope) @ (r**2), "weighted Jensen")
    return power.sum(axis=1), 2 + 1 / b


def interpolation(x, words, g, bits, v):
    copies, m, d, _ = g.shape
    power, limit = gaussian(v, bits)
    y = np.einsum("a,aij->ij", x, words)
    # Each sign gamma_i tensor gamma_i^T acts on a coefficient matrix by
    # conjugation. Compute its square statistic without the degree formula.
    images = g @ y @ g
    w = np.linalg.norm(np.einsum("bi,bijl->bjl", v, images), axis=(1, 2)) ** 2 / d
    close(abs(x) ** 2 @ power, L * (w - m).sum() / 8, "power observable")
    cost = entropy(y)
    # Compute the entire cross correlation matrix, including off-axis terms.
    left, right = g @ y, y @ g
    corr = np.einsum("bikl,bjkl->bij", left.conj(), right) / d
    close(corr.imag, 0, "real correlations")
    sigma = np.linalg.svd(corr.real, compute_uv=False)
    z = np.log((3 * sigma + np.sqrt(1 + 8 * sigma**2)) / (1 + sigma))
    f = (z * sigma + L - field(z)) / L
    bound(sigma**2, f, "quadratic comparison")
    bound(f.sum() / 2, cost, "cross covariance entropy")

    z = 4 * v.ravel()
    linear = np.einsum("a,aij->ij", x * np.exp((1 - 2 * bits) @ z / 8), words)
    bound(fourth(linear), np.exp(field(z).sum() / 2), "signed field")

    def lognorm(t):
        a = np.einsum("a,aij->ij", x * np.exp(t * power), words)
        p = 4 / (2 - t)
        return log((np.linalg.svd(a, compute_uv=False) ** p).mean()) / p

    for t in (0.125, 0.5, 1.0):
        bound(lognorm(t), t * copies * log(limit) / 2, "interpolated norm")
    h = 0.0005
    slope = (lognorm(-2 * h) - 8 * lognorm(-h) + 8 * lognorm(h) - lognorm(2 * h)) / (
        12 * h
    )
    close(slope, L * (w.sum() / 2 - cost) / 4, "entropy derivative")
    bound(slope, copies * log(limit) / 2, "entropy bound")


def chirality(y, g, v):
    # Project separately on the two sides. The product of local chiralities
    # fixes the degree parity in each block, even for correlated inputs.
    copies, m, d, _ = g.shape
    p = np.array([(1j ** (m // 2)) * reduce(np.matmul, block) for block in g])
    close(p @ p, np.eye(d), "chirality square")
    close(p[:, None] @ g + g @ p[:, None], 0, "chirality reversal")

    def power(x):
        return (
            np.linalg.norm(np.einsum("bi,bijl->bjl", v, g @ x @ g), axis=(1, 2)) ** 2
            / d
        )

    total, mean_cost, mean_w = 0, 0, np.zeros(copies)
    for outcomes in product((-1, 1), repeat=2 * copies):
        a, b = np.array(outcomes).reshape(2, copies, 1, 1)
        left = reduce(np.matmul, (np.eye(d) + a * p) / 2)
        right = reduce(np.matmul, (np.eye(d) + b * p) / 2)
        x = left @ y @ right
        close(p @ x @ p, a * b * x, "measured parity")
        prob = np.vdot(x, x).real / d
        total += prob
        if prob > 0:
            mean_cost += prob * entropy(x / sqrt(prob))
            mean_w += power(x)
    close(total, 1, "local probabilities")
    bound(mean_cost, entropy(y), "local entropy")
    close(mean_w, power(y), "local power")


def blocks(rng, n, copies):
    g = generators(n, copies)
    m, d = 2 * n, 2 ** (n * copies)
    bits = np.array(list(product((0, 1), repeat=m * copies)))
    flat = g.reshape(-1, d, d)
    words = np.array([reduce(np.matmul, flat[row == 1], np.eye(d)) for row in bits])
    degrees = bits.reshape(-1, copies, m).sum(axis=2)
    crossings = np.kron(np.eye(copies, dtype=int), np.tril(np.ones((m, m), int), -1))
    sign = (-1) ** ((bits @ crossings @ bits.T) % 2)
    raw = rng.normal(size=len(words)) + 1j * rng.normal(size=len(words))
    raw /= np.linalg.norm(raw)
    y = np.einsum("a,aij->ij", raw, words)
    v = rng.normal(size=(copies, m))
    v[0, -1] = 0
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    chirality(y, g, v)
    for parity in product((0, 1), repeat=copies):
        x = raw * np.all(degrees % 2 == parity, axis=1)
        prob = np.vdot(x, x).real
        x /= sqrt(prob)
        if copies > 1:
            bound(2, np.linalg.matrix_rank(x.reshape(2**m, -1)), "correlated blocks")
        transfer(x, words, bits, sign, np.repeat(rng.uniform(1 / 3, 1, copies), m))
        transfer(x, words, bits, sign, np.linspace(1 / 3, 1, len(flat)))
        interpolation(x, words, g, bits, v)
        interpolation(x, words, g, bits, np.ones_like(v) / sqrt(m))

    # Start with the first m-1 directions and pad with a local qubit.
    aux = np.diag([1, -1])
    padded = np.kron(y, np.diag([1, 0]))
    for block in g:
        odd = block[:-1]
        ext = np.kron(odd, aux)
        extra = np.kron(np.eye(d), [[0, 1], [1, 0]])
        close(extra @ ext + ext @ extra, 0, "odd extension")
        close(
            ext @ padded @ ext, np.kron(odd @ y @ odd, np.diag([1, 0])), "zero padding"
        )
    close(entropy(sqrt(2) * padded), entropy(y), "padding cost")


def endpoints():
    n = 3
    g = generators(n, 1)[0]
    identity = np.eye(2**n)
    pairs = 1j * g[::2] @ g[1::2]
    for s in (1 / 3, 0.4, 0.7, 0.99, 1):
        v = (3 * s - 1) / (6 * s - 1 - s * s)
        y = reduce(np.matmul, sqrt(1 - v) * identity + sqrt(s * v) * pairs)
        close(fourth(y), constant(s) ** n, "paired extremizer")
    # Dropping fixed parity gives a false contraction already at s=1/3.
    mixed = (identity + 3 ** (-0.25) * g[0] / 4) / sqrt(1 + 1 / 16)
    bound(1.05, fourth(mixed), "mixed-parity negative control")
    # Even total degree cannot replace fixed parity within each block.
    # Flip the first bit of each of two length-two strings in both arrays.
    p = np.zeros(16)
    p[[0, 10]] = 1 / sqrt(2)
    flip = np.eye(4)[::-1]
    factors = [flip, np.eye(4)] * 2
    # The only occupied strings are 0000 and 1010, with no within-block crossings.
    sign = np.ones((16, 16))
    close(quadratic(sign, p, p, factors), 1, "global parity original")
    close(quadratic(sign, p, p, list(map(sharp, factors))), -1, "global parity control")


if __name__ == "__main__":
    rng = np.random.default_rng(20261228)
    endpoints()
    for n, copies in ((1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (1, 3)):
        blocks(rng, n, copies)
    print(
        "Passed Clifford fourth moments, parity sectors and entropy on up to three blocks."
    )
