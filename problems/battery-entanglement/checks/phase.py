"""One-bit interpolation and the uniform odd-size preparation correction."""

from math import sqrt

import numpy as np
from clifford import generators
from cost import require
from entropy import h

STAR = 0.294406522187513


def close(a, b):
    if not np.allclose(a, b, rtol=2e-11, atol=2e-11):
        raise ArithmeticError(("residual", np.max(abs(a - b))))


def pure(v):
    return h(np.linalg.svd(v, compute_uv=False) ** 2)


def phase(v0, v1, a, p):
    """The inputs are normalized coefficient matrices with arbitrary overlap."""
    b0, b1 = v0.ravel(), v1.ravel()
    rho = (1 - p) * np.outer(b0, b0.conj()) + p * np.outer(b1, b1.conj())
    x = np.trace(a @ rho).real
    cross = np.vdot(b0, a @ b1 - x * b1)
    relative = 1j * np.exp(-1j * np.angle(cross))
    ensemble = np.zeros_like(rho)
    costs = []
    for sign in (-1, 1):
        v = sqrt(1 - p) * b0 + sign * sqrt(p) * relative * b1
        ensemble += np.outer(v, v.conj()) / 2
        if np.linalg.norm(v) < 1e-12:
            continue
        v /= np.linalg.norm(v)
        close(np.vdot(v, a @ v), x)
        costs.append(pure(v.reshape(v0.shape)))
    close(ensemble, rho)
    require(
        min(costs) <= (1 - p) * pure(v0) + p * pure(v1) + h([p, 1 - p]) + 1e-10,
        "one bit",
    )


def trial(n):
    m, d = 2 * n + 1, 2**n
    gamma = generators(n, 1)[0]
    chirality = (-1j) ** n * np.linalg.multi_dot(gamma)
    family = [*gamma, chirality]
    unit = np.eye(d)
    x = np.array([[0, 1], [1, 0]])
    embed = np.vstack((unit, -unit)) / sqrt(2)
    close(np.kron(x, unit) @ embed, -embed)
    battery = [np.kron(np.diag([1, -1]), u) for u in family]
    product = np.diag([1.0] + [0.0] * (d - 1))
    w0 = (2 * m - 1) / m**2
    count = 0
    for target in (w0, (1 + w0) / 2, 1 - 2 * STAR / n, 1 - 0.2 / n, 1 - 1e-6 / n, 1):
        if target < w0:
            continue
        v = min(STAR, n * (1 - target) / 2)
        high = (sqrt(1 - v) * unit + sqrt(v) * chirality) / sqrt(d)
        w1 = 1 - 4 * (m - 1) * v / m**2
        eta = (target - w0) / (w1 - w0)
        require(0 <= eta <= 1, "odd endpoint bracket")
        coeff = embed @ (sqrt(1 - eta) * product + 1j * sqrt(eta) * high)
        observed = sum(b @ coeff @ a for b, a in zip(battery, family)) / m
        close(np.vdot(coeff, coeff), 1)
        close(np.vdot(observed, observed), target)
        a = 0.5 + sqrt(v * (1 - v))
        close(pure(high), n - 1 + h([a, 1 - a]))
        law = (1 - eta) * product + eta * high @ high
        close(pure(coeff), h(np.diag(law).real))
        phase_bound = eta * pure(high) + h([eta, 1 - eta])
        require(pure(coeff) <= phase_bound + 1e-10, "trial entropy")
        count += 1
    return count


def main():
    rng = np.random.default_rng(46259)

    def state(rows, cols):
        v = rng.standard_normal((rows, cols)) + 1j * rng.standard_normal((rows, cols))
        return v / np.linalg.norm(v)

    count = 0
    for r, s in ((2, 2), (3, 5), (5, 3), (7, 8)):
        for _ in range(30):
            a = state(r * s, r * s)
            a = a + a.conj().T
            v = state(r, s)
            b = state(r, s)
            for p in (0.0, 0.5, 1.0, rng.uniform()):
                phase(v, b, a, p)
                phase(v, 1j * v, np.zeros_like(a), p)
                count += 2
    brackets = sum(trial(n) for n in range(1, 6))
    print(
        f"Checked {count} pure-state interpolations and {brackets} odd endpoint targets."
    )


if __name__ == "__main__":
    main()
