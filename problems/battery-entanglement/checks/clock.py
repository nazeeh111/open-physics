"""Build the autonomous swap charger term by term, then propagate it directly.

In tensor order the registers are clock, physical battery, copy, auxiliary.
np.linalg.eigh sees the full Hamiltonian, without the proof's change of basis.
The battery is in a pure ground state before each run.
"""

from functools import reduce
from math import pi, sqrt

import numpy as np

I, X, Y, Z = (
    np.array(a, complex)
    for a in (
        [[1, 0], [0, 1]],
        [[0, 1], [1, 0]],
        [[0, -1j], [1j, 0]],
        [[1, 0], [0, -1]],
    )
)


def tensor(*ops):
    return reduce(np.kron, ops)


def near(a, b, tag, tol=8e-10):
    if (
        np.shape(a) != np.shape(b)
        or not np.isfinite(a).all()
        or not np.isfinite(b).all()
    ):
        raise ArithmeticError(tag)
    delta = np.max(np.abs(a - b))
    if delta > tol:
        raise ArithmeticError((tag, delta))


def at(n, i, p):
    return tensor(*(p if j == i else I for j in range(n)))


def propagator(c):
    vals, basis = np.linalg.eigh(c)
    near(c, c.conj().T, "Hermitian")

    def evolve(state, t):
        return basis @ (np.exp(-1j * t * vals) * (basis.conj().T @ state))

    return max(abs(vals)), evolve


def instance(n, scalar_square):
    # H=sum of anti-commuting Jordan-Wigner strings. The last register is auxiliary.
    h = sum(tensor(*([Z] * i + [X] + [I] * (n - i - 1))) for i in range(n))
    terms = [(i, Z, p) for i, p in enumerate([X, Y, Z][:n])]
    if not scalar_square:
        # Distinct axes at one site, and a term on the auxiliary alone.
        terms += [(0, X, 0.33 * Z), (None, I, 0.19 * Y), (1, X, -0.42 * Y)]
    c = sum(tensor(at(n, i, p), q) for i, p, q in terms)
    return h, c, terms


def build(n, terms, c, alpha):
    # The diagonal block at step j uses j real sites and the remaining copy sites.
    blocks = []
    hops = []
    for j in range(n + 1):
        blocks.append(
            sum(
                tensor(at(2 * n, i if i is None or i < j else n + i, p), q)
                for i, p, q in terms
            )
        )
    labels = np.arange(1 << (2 * n + 1))
    for j in range(1, n + 1):
        a, b = 2 * n - j + 1, n - j + 1
        flip = ((labels >> a) ^ (labels >> b)) & 1
        swap = np.eye(len(labels))[labels ^ (flip << a) ^ (flip << b)]
        near(swap @ blocks[j - 1] @ swap, blocks[j], "intertwining")
        hops.append((1 - alpha) * c * sqrt(j * (n + 1 - j)) / n * swap)
    zero = np.zeros_like(blocks[0])
    return np.block(
        [
            [
                alpha * blocks[i]
                if i == j
                else hops[min(i, j)]
                if abs(i - j) == 1
                else zero
                for j in range(n + 1)
            ]
            for i in range(n + 1)
        ]
    )


def check(n, scalar_square, alphas):
    h, c, terms = instance(n, scalar_square)
    H = tensor(h, I)
    radius, evolve = propagator(c)
    if scalar_square:
        near(c @ c, n * np.eye(len(c)), "original involution")
    elif np.linalg.norm(c @ c - radius**2 * np.eye(len(c))) < 0.1:
        raise ArithmeticError("expected a multilevel drive")
    powers, vec = np.linalg.eigh(1j * (c @ H - H @ c))
    target = vec[:, -1]
    vals, states = np.linalg.eigh(h)
    ground = states[:, 0]
    clock = np.eye(n + 1)
    real_h = tensor(np.eye(n + 1), h, np.eye(2**n), I)

    def output(psi):
        # At the far endpoint only the real battery and the last auxiliary
        # carry the target. The old battery state now lives on the copy.
        return np.einsum("ij,k->ikj", psi.reshape(2**n, 2), ground).ravel()

    for alpha in alphas:
        t = pi * n / (2 * radius * (1 - alpha))
        k = build(n, terms, radius, alpha)
        norm_k, advance = propagator(k)
        near(norm_k, radius, "whole norm")
        init = tensor(clock[0], ground, evolve(target, -alpha * t))
        near(real_h @ init, vals[0] * init, "physical ground")
        near(
            np.linalg.svd(init.reshape(n + 1, 2**n, -1)[0], compute_uv=False),
            np.eye(2**n)[0],
            "initial Schmidt rank",
        )
        final = advance(init, t)
        near(
            final,
            (-1j) ** n * tensor(clock[-1], output(target)),
            "full transferred state",
        )

        def power(v, k=k):
            return -2 * np.vdot(k @ v, real_h @ v).imag

        near(power(init), 0.0, "initial power")
        near(power(final), alpha * powers[-1], "signed peak witness")
        # Independent derivative of energy in the original basis.
        step = 1e-5 / radius

        def energy(s, advance=advance, init=init):
            v = advance(init, s)
            return np.vdot(v, real_h @ v).real

        near(
            (energy(t + step) - energy(t - step)) / (2 * step),
            power(final),
            "energy derivative",
            2e-7,
        )
        if scalar_square:
            defect = np.max(np.abs(np.linalg.eigvalsh(k) ** 2 / radius**2 - 1))
            if not 1e-8 < defect <= 4 * (1 - alpha) + 1e-8:
                raise ArithmeticError("squared defect bound")
        # The input clock label must have zero weight at the output.
        if abs(np.vdot(final, tensor(clock[0], output(target)))) > 1e-7:
            raise ArithmeticError("wrong endpoint was accepted")
        print(
            f"sites={n} dimension={len(k)} fraction={alpha:.3f} "
            f"time={t:.6f} power={power(final):.9f}"
        )


if __name__ == "__main__":
    check(2, False, [0.39, 0.625, 0.9])
    check(3, True, [11 / 13, 0.97])
    print(
        "OK. Exact norm, product ground inputs, clock states and both power calculations."
    )
