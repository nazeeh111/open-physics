"""Small matrix checks of the random selector and the all-budget Gibbs bound."""

from math import log, sqrt

import numpy as np

rng = np.random.default_rng(220867)
norm = np.linalg.norm
matrix_power = np.linalg.matrix_power
eye = np.eye
kron = np.kron
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1.0, -1.0])


def adj(m):
    return m.conj().T


def random_matrix(d):
    return rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))


def hermitian(d):
    m = random_matrix(d)
    return (m + adj(m)) / 2


def require(test, error):
    if not test:
        raise ArithmeticError(error)


def quadrature(w, count=512):
    """Poisson kernel minus the common mass, using the periodic trapezoid rule."""
    p = w / 4
    r = (1 - p) / (1 + p)
    angles = 2 * np.pi * np.arange(count) / count
    probs = ((1 - r**2) / (1 - 2 * r * np.cos(angles) + r**2) - p) / count
    require(np.min(probs) > -1e-14, "negative quadrature")
    rule = [(0, p), *zip(np.exp(1j * angles) / r, probs)]
    for j in range(12):
        error = abs(sum(weight * z**j for z, weight in rule) - 1)
        require(error < 1e-12, ("moment", w, j, error))
    return rule


def words():
    """Overlapping noncommuting energy terms and a four-dimensional battery ground."""
    weights = [0.6, 0.4]
    supports = [(0, 1), (1, 2)]
    terms = [kron(kron(X, X), eye(2)), kron(eye(2), kron(Z, Z))]
    h = sum(w * b for w, b in zip(weights, terms))
    ev, vec = np.linalg.eigh(h)
    require(np.sum(abs(ev - ev[0]) < 1e-10) == 4, "ground rank")
    ground = kron(vec[:, :4], eye(2))
    gap = kron(h - ev[0] * eye(8), eye(2))
    terms = [kron(b, eye(2)) for b in terms]
    v0 = kron(eye(8), hermitian(2))
    vi = [
        sum(
            kron(kron(eye(2**i), kron(p, eye(2 ** (2 - i)))), hermitian(2))
            for p in (X, Y, Z)
        )
        for i in range(3)
    ]
    scale = norm(v0 + sum(vi), 2)
    v0 = v0 / scale
    vi = [q / scale for q in vi]
    v = v0 + sum(vi)
    vx = [sum(vi[i] for i in sites) for sites in supports]
    sx = [v - u for u in vx]

    def compress(m):
        return adj(ground) @ m @ ground

    exact = []
    for ell in range(10):
        exact.append(
            sum(
                w * u @ b @ matrix_power(s, ell)
                for w, u, b, s in zip(weights, vx, terms, sx)
            )
        )
    averaged = np.zeros((10, 16, 16), dtype=complex)
    # If neither term is selected, J vanishes. If both are selected,
    # their site-1 coefficients vanish while the two outer sites survive.
    rules = [quadrature(weight) for weight in weights]
    samples = [((0, rules[0][0][1]), x) for x in rules[1]]
    samples += [(x, (0, rules[1][0][1])) for x in rules[0][1:]]
    for (z1, p1), (z2, p2) in samples:
        w = v0 + z1 * vi[0] + z1 * z2 * vi[1] + z2 * vi[2]
        j = 4 * (
            (z1 == 0) * (vi[0] + z2 * vi[1]) @ terms[0]
            + (z2 == 0) * (z1 * vi[1] + vi[2]) @ terms[1]
        )
        prod = p1 * p2 * j
        for ell in range(10):
            averaged[ell] += prod
            prod = prod @ w
    word_error = np.max(abs(averaged - np.array(exact)))
    require(word_error < 1e-11, ("selector", word_error))

    def telescoped(j, k):
        return sum(matrix_power(v, a) @ averaged[j - 1 - a + k] for a in range(j))

    error = 0
    for j in range(1, 6):
        m = matrix_power(v, j)
        positive = compress(m @ gap @ m)
        delta = [m - matrix_power(s, j) for s in sx]
        first = sum(w * d @ b @ d for w, b, d in zip(weights, terms, delta))
        half = compress(first / 2 + telescoped(j, j) - telescoped(2 * j, 0) / 2)
        err = norm(positive - half - adj(half))
        error = max(err, error)
        require(err < 1e-11, ("decomposition", j, err))
    print(
        f"Selector residual {word_error:.3g}, energy decomposition residual {error:.3g}"
    )


def entropy(p, probabilities):
    """Comparison diagonal in the working basis, using an asymmetric D."""
    q = np.array(probabilities)
    d = p * q[:, None] / (q[:, None] + q[None, :])
    require(norm(d + adj(d) - p) < 1e-11, "oriented sum")
    delta = 2 * norm(d * np.sqrt(q))
    require(0 < delta < 1, ("delta", delta))
    a = -log(delta)
    vals, vec = np.linalg.eigh(p)
    root = (vec * np.sqrt(np.maximum(vals, 0))) @ adj(vec)
    for t in np.linspace(0.01, 1, 39):
        rt = (root * q**t) @ root
        spectrum = np.maximum(np.linalg.eigvalsh(rt), 0)
        f = norm(spectrum / max(spectrum), 1 / t) * max(spectrum)
        rhs = delta ** (t + 0.5 * min(t, 1 - t))
        require(f <= rhs + 5e-13, ("Schatten interpolation", t, f, rhs))
    for n in (2, 3, 5, 11):
        for t in rng.dirichlet(np.ones(n), size=5):
            z = eye(len(p))
            for u in t:
                z = z @ (root * q**u) @ root
            left = abs(np.trace(z))
            right = delta ** (1 + min(0.5, 1 - max(t)))
            require(left <= right + 5e-13, ("cyclic trace", n, left, right))
    s = a / 2
    gibbs = np.diag(np.log(q)) + s * p
    log_z = np.logaddexp.reduce(np.linalg.eigvalsh(gibbs))
    require(log_z <= 3 * s * delta + 5e-13, ("Gibbs", delta, log_z))
    measured = np.sum(np.abs(vec) ** 2 * q[:, None] * np.exp(s * vals))
    return log_z / (3 * s * delta), log(measured) / (3 * s * delta)


def gibbs():
    count = 0
    for n in (2, 3, 7, 16):
        for _ in range(25):
            q = np.exp(-rng.uniform(0, 30, n))
            q /= q.sum()
            m = random_matrix(n)
            p = m @ adj(m)
            p *= 0.98 / norm(p, 2)
            entropy(p, q)
            count += 1
    # Rank-one tilt whose comparison has strongly mismatched eigenvalues.
    # Replacing the Gibbs functional by tr sigma exp(s P) fails dramatically.
    for eps in (1e-2, 1e-4, 1e-6, 1e-8, 1e-10):
        v = np.array([sqrt(eps), sqrt(1 - eps)])
        ratio, shortcut = entropy(np.outer(v, v), [1 - eps**2, eps**2])
        count += 1
    require(shortcut > 100, ("weak stress test", ratio, shortcut))
    print(
        f"{count} Gibbs tests, stressed log ratio {ratio:.4g}, measurement shortcut {shortcut:.4g}"
    )


def flag():
    # Use the same conservative ceiling and rounding as the existence proof.
    # This checks the entropy estimate only, not a finite onset for random matrices.
    for log_cap in (15.0, 16.0, 32.0, 128.0, 250.0):
        log_m = log(2) * np.floor((2 * log_cap - log(8 * 32**2)) / log(2))
        require(1 + log_cap + log(2 * log_m) <= log_m, ("cutoff", log_cap))
        for budget in (np.exp(-log_cap), 0.01, 1.0, log_m, 2 * log_m, 1000):
            p = min(1, budget / (2 * log_m))
            h = 0 if p == 1 else -p * log(p) - (1 - p) * np.log1p(-p)
            require(h + p * log_m <= budget, ("flag", log_cap, budget))
    print("Flag entropy checks passed")


if __name__ == "__main__":
    words()
    gibbs()
    flag()
