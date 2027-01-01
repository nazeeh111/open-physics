"""Numerical tests of the product and classical-input calculations.

Use Python 3.11 or later with NumPy. Matrix formulas are checked against
independent spectral or singular-value calculations on the channel outputs.
These checks complement the proofs. They do not optimize over signals.
"""

from itertools import product
from math import atanh, cos, cosh, exp, fsum, lgamma, log, log1p, sin, sinh, sqrt
from typing import NamedTuple

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O so the checks are active.")

SEED = 20270101
PAULI = np.array(
    [[[1, 0], [0, 1]], [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]],
    dtype=complex,
)
CHARACTERS = np.array([[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]], float)


def pure(rng):
    v = rng.normal(size=2) + 1j * rng.normal(size=2)
    return v / np.linalg.norm(v)


def mixed(rng, dim, rank):
    a = rng.normal(size=(dim, rank)) + 1j * rng.normal(size=(dim, rank))
    rho = a @ a.conj().T
    return rho / np.trace(rho).real


def bloch(x):
    return np.array([np.vdot(x, V @ x).real for V in PAULI[1:]])


def family(q, K, split):
    b = sqrt(K * q)
    return np.array([1 - q + b, q * (1 + split), q * (1 - split), 1 - q - b]) / 2


class Channel(NamedTuple):
    weights: np.ndarray
    triples: np.ndarray
    multipliers: np.ndarray
    margins: np.ndarray


def channel(p):
    """The two rows of margins are the nearby and opposite axis tests."""
    assert np.isclose(sum(p), 1) and np.min(p) >= 0 and np.count_nonzero(p) >= 3
    c = np.array([np.prod(np.delete(p, i)) for i in range(4)])
    lam = CHARACTERS @ p
    d = np.sqrt(1 - lam**2)
    margins = 16 * sum(c) - np.array([d * (lam @ lam - 1 - lam**2), d**2 * (1 - d)])
    return Channel(p, c, lam, margins)


def outputs(N, x):
    """As in the paper E is represented in the transposed convention."""
    A = ((PAULI @ x) * np.sqrt(N.weights[:, None])).T
    return A, A @ A.conj().T, A.conj().T @ A


class Spectral(NamedTuple):
    amplitude: np.ndarray
    receiver: np.ndarray
    receiver_power: np.ndarray
    environment_power: np.ndarray
    support: np.ndarray
    slope: float
    factor: float


def spectral(N, x, s):
    A, B, E = outputs(N, x)
    w, V = np.linalg.eigh(B)
    h, U = np.linalg.eigh(E)
    # Omit the two exact zero eigenvalues before taking small powers.
    assert np.max(abs(h[:2])) < 1e-12 and w[0] > 0 and h[2] > 0
    Epow = (U[:, 2:] * h[2:] ** s) @ U[:, 2:].conj().T
    Bpow = (V * w**s) @ V.conj().T
    support = U[:, 2:] @ U[:, 2:].conj().T
    t = log(w[1] / w[0]) / 2
    slope = (w[1] ** s - w[0] ** s) / (w[1] - w[0]) if t > 1e-9 else s * 0.5 ** (s - 1)
    factor = 2 * cosh(t) * (sinh((1 - s) * t) / sinh(s * t) if t else (1 - s) / s)
    return Spectral(A, B, Bpow, Epow, support, slope, factor)


def gap(N, x, y, s):
    a, b = spectral(N, x, s), spectral(N, y, 1 - s)
    c = N.triples
    C = sum(c)
    delta = abs(x[0] * y[1] - x[1] * y[0]) ** 2
    rho = np.outer(x, x.conj())
    omitted = sum(ci * V @ rho @ V for ci, V in zip(c, PAULI))
    W = 1 - np.trace(b.receiver @ omitted).real / C
    residual = b.amplitude @ (
        np.eye(4) - a.support
    ) @ b.amplitude.conj().T - 4 * delta * omitted / np.linalg.det(a.receiver)
    direct = (
        np.trace(a.receiver_power @ b.receiver_power).real
        - np.trace(a.environment_power @ b.environment_power).real
    )
    f, g = a.factor, b.factor
    T = N.multipliers @ N.multipliers
    formula = delta * a.slope * b.slope * ((1 - T) / 2 + 4 * C * (f + g + W * f * g))
    errors = np.array([np.max(abs(residual)), abs(direct - formula)])
    assert max(errors) < 1e-9, (N, s, errors)
    if np.min(N.margins) >= 0:
        assert direct >= -1e-10
    return direct, errors


def check_powers():
    rng = np.random.default_rng(SEED)
    laws = [rng.dirichlet([1.0] * 4) for _ in range(400)]
    laws += [np.insert(rng.dirichlet([1.0] * 3), i % 4, 0) for i in range(400)]
    laws += [
        family(q, K, c)
        for q, K, c in product(
            [1e-3, 1e-5, 1e-7],
            [2.5, 3.9, 4.1, 7.9, 8.1, 12.0],
            [-1.0, -0.5, 0.0, 0.5, 1.0],
        )
    ]
    laws += [
        np.array([1 + 3 * t, 1 - t, 1 - t, 1 - t]) / 4
        for t in [0.01, 2 / 3, 0.7, 0.75, 0.8, 0.92]
    ]
    tested = 0
    opposite = 0
    nearby = 0
    worst = np.zeros(2)
    for law in laws:
        N = channel(law)
        for s in [1e-4, 0.05, 0.25, 0.5, 0.75, 0.95, 0.9999]:
            for _ in range(2):
                _, errors = gap(N, pure(rng), pure(rng), s)
                worst = np.maximum(worst, errors)
                tested += 1
        for j, V in enumerate(PAULI[1:]):
            _, vectors = np.linalg.eigh(V)
            x, y = vectors.T
            value, errors = gap(N, x, y, 0.5)
            worst = np.maximum(worst, errors)
            tested += 1
            if N.margins[1, j] < -1e-10:
                assert value < 0
                opposite += 1
            # At a fixed small angle only test a tangent sign separated
            # from zero. The theorem itself allows an arbitrarily small angle.
            z = 0.001
            value, errors = gap(N, x, cos(z) * x + sin(z) * y, 0.5)
            worst = np.maximum(worst, errors)
            tested += 1
            if N.margins[0, j] < -1e-5:
                assert value < 0
                nearby += 1
    assert tested == 17920 and min(opposite, nearby) > 0
    print(f"Power comparisons: {tested} pairs on {len(laws)} laws.")
    print(f"Strict reversals checked: {nearby} nearby, {opposite} opposite.")
    print(f"Largest minor and gap residuals: {worst[0]:.3g}, {worst[1]:.3g}.")


def check_root():
    rng = np.random.default_rng(SEED + 1)
    laws = [rng.dirichlet([1.0] * 4) for _ in range(300)]
    laws += [np.insert(rng.dirichlet([1.0] * 3), i % 4, 0) for i in range(300)]
    worst = 0.0
    for law in laws:
        N = channel(law)
        x, y = pure(rng), pure(rng)
        lam = N.multipliers
        Q = np.diag(lam**2)
        Ax, _, _ = outputs(N, x)
        Ay, _, _ = outputs(N, y)
        n, m = bloch(x), bloch(y)
        c, s = np.linalg.norm(n + m) / 2, np.linalg.norm(n - m) / 2
        a, b = (n + m) / (2 * c), (n - m) / (2 * s)
        d = np.cross(a, b)
        A, B, C = a @ Q @ a, b @ Q @ b, d @ Q @ d
        F, D = a @ Q @ d, a @ Q @ b
        Mb, Md = A * B - D * D, A * C - F * F
        H = np.array([[A, s * F], [s * F, c * c + s * s * C]])
        zE = np.linalg.eigvalsh(H)[1]
        L = 1 + c * c * A - s * s * B
        zB = (L + sqrt(max(0, L * L - 4 * c * c * (A - s * s * Mb)))) / 2
        P = zE * zE - L * zE + c * c * (A - s * s * Mb)
        zB0 = np.linalg.svd(Ax.conj().T @ Ay, compute_uv=False).sum() ** 2
        zE0 = np.linalg.svd(Ax @ Ay.conj().T, compute_uv=False).sum() ** 2
        residual = P - s * s * ((np.trace(Q) - 1) * zE - c * c * Mb - Md)
        worst = max(worst, abs(zB - zB0), abs(zE - zE0), abs(residual))
        if sum(sorted(lam**2)[1:]) <= 1:
            assert zB0 >= zE0 - 1e-11
    assert worst < 1e-10
    print(f"Root fidelities: {len(laws)} pairs, largest residual {worst:.3g}.")


def repeat(n, split):
    q = 1 / n
    law = family(q, 7.5, split)
    assert channel(law).margins.min() > 0
    P = law[0] + law[1]
    alpha, beta = abs(law[0] - law[1]) / P, abs(law[3] - law[2]) / (1 - P)

    def term(j):
        weight = exp(
            lgamma(n + 1)
            - lgamma(j + 1)
            - lgamma(n - j + 1)
            + j * log(P)
            + (n - j) * log1p(-P)
        )
        z = 2 * (2 * j - n) * atanh(2 * P - 1)
        u = min(1.0, alpha**j * beta ** (n - j))
        B = max(-z, 0) + log1p(exp(-abs(z)))
        E = ((1 + u) * log1p(u) + (1 - u) * log1p(-u)) / 2 if u < 1 else log(2)
        return weight * B, weight * E

    B, E = map(fsum, zip(*(term(j) for j in range(n + 1))))
    upper = exp(-7.5 / 2) * (sqrt(22 / 105) * (1196 / 1419) + 4 / 3 * exp(-36))
    lower = exp(-4 * (1 + q) / (1 - 2 * q)) / 2
    assert B < upper and E > lower and upper < 0.998 * lower
    if n == 3000 and split == 0:
        assert np.allclose(law, np.array([3149, 1, 1, 2849]) / 6000, atol=1e-14, rtol=0)
        assert round(E - B, 6) == 0.000543
    print(f"{n:6}   {split:4.1f}   {B:.9f}   {E:.9f}   {E - B:.9f}")


def entropy(P):
    w = np.linalg.eigvalsh(P)
    assert min(w) > -1e-11
    w = w[w > 1e-15]
    return -np.dot(w, np.log(w))


def uncertainty(P, Q):
    return entropy(P) + entropy(Q) - entropy(P + Q)


def binary(t):
    a, b = (1 + t) / 2, (1 - t) / 2
    return -a * np.log2(a) - b * np.log2(b)


def coefficient(N, n):
    lam = N.multipliers
    t2 = np.dot(n * lam, n * lam)
    h = binary(sqrt(t2))
    inv_f = (1 - h) / t2 if t2 > 1e-10 else 1 / (2 * log(2))
    return 1 - (16 * sum(N.triples) - inv_f * (n**2 @ (lam**2 * (1 - lam**2)))) / (
        (1 - t2) * h
    )


def check_side_systems():
    rng = np.random.default_rng(SEED + 2)
    tested = compared = 0
    for i in range(250):
        A = mixed(rng, 4, 1 + i % 4)
        D = mixed(rng, 4, 4 - i % 4)
        P = mixed(rng, 3, 1 + i % 3) * (i + 1) / 251
        Q = mixed(rng, 3, 3 - i % 3) * (250 - i) / 251
        a, V = np.linalg.eigh(A)
        b, W = np.linalg.eigh(D)
        left = uncertainty(np.kron(A, P), np.kron(D, Q))
        right = sum(
            abs(U) ** 2 * uncertainty(max(a[j], 0) * P, max(b[k], 0) * Q)
            for (j, k), U in np.ndenumerate(V.conj().T @ W)
        )
        assert left <= right + 1e-10
        t = rng.uniform(0, 1)
        a, b = (1 + t) / 2, (1 - t) / 2
        assert (
            uncertainty(a * P, b * Q) + uncertainty(b * P, a * Q)
            >= binary(t) * uncertainty(P, Q) - 1e-11
        )
        assert (
            abs(
                uncertainty(a * P, b * P)
                + uncertainty(b * P, a * P)
                - binary(t) * uncertainty(P, P)
            )
            < 1e-11
        )
        x = pure(rng)
        y = np.array([-x[1].conj(), x[0].conj()])
        for p in (
            rng.dirichlet([1.0] * 4),
            np.insert(rng.dirichlet([1.0] * 3), i % 4, 0),
            family(1e-4, 2.4, 1),
        ):
            N = channel(p)
            _, Bx, Ex = outputs(N, x)
            _, By, Ey = outputs(N, y)
            H_B = uncertainty(np.kron(Bx, P), np.kron(By, Q))
            # Use the physical complement with the side system unchanged.
            H_E = uncertainty(np.kron(Ex.T, P), np.kron(Ey.T, Q))
            rho = coefficient(N, bloch(x))
            assert H_E <= rho * H_B + 1e-10
            tested += 1
            lam = N.multipliers
            if max((1 - lam**2) * (1 - binary(abs(lam)))) <= 16 * sum(N.triples):
                assert rho <= 1 + 1e-10 and H_E <= H_B + 1e-10
                compared += 1
    print(
        f"Side systems: 250 spectral tests, {tested} axes, {compared} meeting the sufficient condition."
    )


def check_strings():
    """Compute all four labels directly, with correlated quantum memory."""
    rng = np.random.default_rng(SEED + 3)
    for weights in [(13, 1, 0, 6), (14, 1, 1, 3), (5, 1, 0, 1), (13, 1, 1, 2)]:
        N = channel(np.array(weights) / sum(weights))
        factors = []
        rho = 0.0
        for _ in range(2):
            x = pure(rng)
            y = np.array([-x[1].conj(), x[0].conj()])
            factors.append([outputs(N, x), outputs(N, y)])
            rho = max(rho, coefficient(N, bloch(x)))
        assert 0 < rho < 1
        joint_B = []
        joint_E = []
        for i, j in product(range(2), repeat=2):
            _, B0, E0 = factors[0][i]
            _, B1, E1 = factors[1][j]
            P = [0.44, 0.07, 0.13, 0.36][2 * i + j] * mixed(rng, 2, 2)
            joint_B.append(np.kron(np.kron(B0, B1), P))
            joint_E.append(np.kron(np.kron(E0.T, E1.T), P))
        H_B = sum(map(entropy, joint_B)) - entropy(sum(joint_B))
        H_E = sum(map(entropy, joint_E)) - entropy(sum(joint_E))
        assert 0 <= H_E <= rho * H_B + 1e-10
    print("Two-site comparisons with correlated labels and quantum memory passed.")


if __name__ == "__main__":
    check_powers()
    check_root()
    print("     n    c/q      H(L|B)        H(L|E)      I_c (nats)")
    for n, split in product([2000, 3000, 12000], [0.0, 0.5, 1.0]):
        repeat(n, split)
    check_side_systems()
    check_strings()
    print("All numerical checks passed.")
