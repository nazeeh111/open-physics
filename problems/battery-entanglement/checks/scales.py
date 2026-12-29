"""Check finite-size corrections and a formation ensemble. Python 3.11+, NumPy 2+.

All dual objectives here use natural logs. The large-m walk uses a binomial
recurrence independent of the integer counter and deficit solver in cost.py.
Convergence tests are regressions, not the analytical error bounds.
"""

from math import atanh, log, log1p, pi, sqrt

import numpy as np
from cost import Model, require
from entropy import f, h


def walk(m):
    size = m // 2
    j = np.arange(size + 1)
    # For odd m fix the singleton by a global flip. For even m keep both signs.
    squares = ((m - 4 * j) / m) ** 2
    logs = np.zeros(size + 1)
    logs[1:] = np.cumsum(np.log((size + 1 - j[1:]) / j[1:]))
    logs -= logs.max()
    logs -= log(np.exp(logs).sum())
    return squares, logs


def objective(squares, logs, target, lo, hi):
    for _ in range(62):
        t = (lo + hi) / 2
        terms = logs + t * squares
        c = terms.max()
        p = np.exp(terms - c)
        total = p.sum()
        mean = np.sum(p * squares) / total
        if mean < target:
            lo = t
        else:
            hi = t
    require(abs(mean - target) < 2e-11, ("bisection", mean, target))
    return t * target - c - log(total), t


def psi(a, scale):
    z = np.linspace(0, 10, scale + 1)
    logs = -(z**4) / 12 + log(20 / (scale * sqrt(2 * pi)))
    logs[[0, -1]] -= log(2)
    return objective(z * z, logs, a, -8, 3)[0]


def check_scales():
    critical = {a: psi(a, 8192) for a in (0.5, 1, 2)}
    for a, constant in critical.items():
        require(abs(psi(a, 2048) - constant) < 1e-11, "quartic quadrature refinement")
    print(f"Commuting benchmark, Psi(1) = {critical[1]:.10f} nats")
    for parity in (0, 1):
        previous = [float("inf")] * 2
        for size in (32, 256, 2048, 16384):
            m = 2 * size + parity
            n = m / 2
            squares, logs = walk(m)
            errors = [0, 0]
            for i, target in enumerate(
                [*(a / sqrt(n) for a in critical), 0.25, 0.6, 0.81]
            ):
                cost, t = objective(squares, logs, target, 0.0, 6 * n)
                if size == 32:
                    ref = Model([1] * m).at(target)
                    require(abs(ref.upper * log(2) - cost) < 1e-11, "integer walk cost")
                    require(abs(ref.tilt - t) < 1e-10, "tilt")
                if i < 3:
                    a = list(critical)[i]
                    est = a * sqrt(n) / 2 - 0.25 * log(n) + critical[a]
                    group = 0
                else:
                    x = sqrt(target)
                    rate = ((1 + x) * log1p(x) + (1 - x) * log1p(-x)) / 2
                    est = n * rate - log(2) + log1p(-atanh(x) * (1 - target) / x) / 2
                    est -= parity * log((1 + sqrt(1 - target)) / 2) / 2
                    group = 1
                errors[group] = max(errors[group], abs(cost - est))
            require(
                all(a < b for a, b in zip(errors, previous)),
                ("finite corrections", m, errors, previous),
            )
            previous = errors
        print(
            f"m={m}. Max errors in nats, benchmark window {errors[0]:.4g}, fixed fractions {errors[1]:.4g}"
        )
        require(
            errors[0] < 0.02 and errors[1] < 0.002, ("limiting correction", m, errors)
        )


def check_ensemble(m):
    # Repeat the Hubbard-Stratonovich construction, then compare it to a
    # density matrix obtained by direct diagonalization of the walk square.
    d = (m - 1) // 2
    b = 1 - 2 * d / m
    target = 0.7
    lam = Model([1] * m).at(target).tilt
    z, weights = np.polynomial.hermite.hermgauss(96)
    eye = np.eye(2**d)
    flips = np.array([eye[np.arange(len(eye)) ^ (1 << j)] for j in range(d)])
    mean_flip = flips.mean(axis=0)
    linear = b * eye + (1 - b) * mean_flip
    eig, u = np.linalg.eigh(linear)
    law = np.exp(lam * eig**2)
    law /= law.sum()
    expected = (u * law) @ u.T
    actual = np.zeros_like(expected)
    cost = 0.0
    for node, weight in zip(z, weights):
        t = 2 * sqrt(lam) * node
        for ref in (-1, 1):
            y = ref * np.tanh(2 * t / m)
            mass = weight * np.cosh(2 * t / m) ** d * np.exp(ref * b * t) / 2
            p = (1 + sqrt(max(0, 1 - y * y))) / 2
            # Compute the small amplitude from y, avoiding cancellation.
            v = np.array([sqrt(p), y / (2 * sqrt(p))])
            block = (np.outer(v, v) + np.outer(v[::-1], v[::-1])) / 2
            mixture = np.ones((1, 1))
            for _ in range(d):
                mixture = np.kron(mixture, block)
            actual += mass * mixture
            cost += mass * d * h([p, 1 - p])
    norm = np.trace(actual)
    actual /= norm
    cost /= norm
    require(np.max(abs(actual - expected)) < 5e-12, "Gaussian binary preparation")
    require(
        abs(np.trace(actual @ linear @ linear) - target) < 1e-11, "power of ensemble"
    )
    require(
        d - h(law) - 1e-11
        <= cost
        <= d * (1 - f(max(0, 1 - target / (1 - b) ** 2))) + 1e-11,
        "formation sandwich",
    )
    rng = np.random.default_rng(1024 + m)
    for _ in range(64):
        v = rng.normal(size=len(eye)) + 1j * rng.normal(size=len(eye))
        v /= np.linalg.norm(v)
        y = np.vdot(v, mean_flip @ v).real
        require(
            h(abs(v) ** 2) >= d * (1 - f(1 - y * y)) - 1e-11,
            "conditional entropy bound",
        )


if __name__ == "__main__":
    check_scales()
    for m in range(3, 12):
        check_ensemble(m)
    print(
        "OK. Tilted mixtures, binary formation bounds, and both finite-size corrections."
    )
