"""Compression to a degenerate ground space and the measured entropy bound.

Run with python3.13 -OB checks/interpolate.py and NumPy >= 2.
"""

from math import log, log1p, sqrt

import numpy as np

# isort: split
from time_power import (
    I,
    P,
    X,
    Z,
    adj,
    expm,
    kron,
    norm,
    op,
    require_close,
    spin,
    unit,
)


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def entropy_test(power, gain, u, ceiling):
    """Test the exponential comparison on the four-dimensional ground block."""
    xi = 3 + sqrt(8)
    z = xi * u
    M = (2 + 72 * z + 72 * z**2) * np.exp(2 * z) - 2
    B = (
        sqrt(146 / xi)
        * np.exp(u + z)
        * ((1 + u) * z * (1 + z) + z * (1 + 3 * z + z**2))
    )
    # Diagonal mixture of |g0,0> and |g1,1>. Adding coherence preserves the
    # two populations, so the relative entropy to sigma is log(2) - S(rho).
    sigma = np.diag([0.5, 0, 0, 0.5])
    check(abs(np.trace(sigma @ power)) <= M + 1e-12, "separable first moment")
    check(abs(np.trace(sigma @ gain)) <= u * M + 1e-12, "separable energy gain")
    second = np.trace(sigma @ power @ power).real
    check(second <= ceiling * B**2 + 1e-12, "compressed second moment")
    values, basis = np.linalg.eigh(power)
    weights = np.diag(adj(basis) @ sigma @ basis).real
    require_close(weights @ (values**2), second)
    for cap in (max(1, ceiling), 2, 8):
        scale = log(cap) / cap
        moments = {}
        for sign in (-1, 1):
            moments[sign] = weights @ np.exp(sign * scale * values)
            upper = 1 + scale * M + (cap - 1 - log(cap)) * B**2 / cap
            check(moments[sign] <= upper + 1e-12, "exponential moment")
        for coherence in (0, 0.4, 1):
            rho = sigma.astype(complex)
            rho[0, 3], rho[3, 0] = 0.5j * coherence, -0.5j * coherence
            cost = log(2) + sum(p * log(p) for p in np.linalg.eigvalsh(rho) if p > 0)
            rate = np.trace(rho @ power).real
            mean = np.trace(rho @ gain).real / u if u else 0
            check(
                scale * abs(rate)
                <= cost + log(moments[1 if rate >= 0 else -1]) + 1e-12,
                "measured relative entropy inequality",
            )
            check(
                scale * max(abs(rate), mean) <= cost + log1p(M + B**2) + 1e-12,
                "instantaneous and average power bound",
            )


def compressed_energy(v, columns, gap, u):
    state = expm(v, u) @ columns
    return adj(state) @ gap @ state


def compression():
    rng = np.random.default_rng(20261228)

    def auxiliary():
        a = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        return a + adj(a)

    ceilings = []
    residual = 0
    for _ in range(12):
        # ZZ and XX on adjacent bonds anticommute. Their normalized sum
        # and XX on the first bond commute, giving a rank-two joint + space.
        x, z, r = rng.uniform(0.1, 1.2, size=3)
        length = np.hypot(x, z)
        q = (z * kron(Z, Z, I) + x * kron(I, X, X)) / length
        s = kron(X, X, I)
        g = x + z + r  # all terms meet the middle qubit
        h = -(length * q + r * s) / g
        ground = -(length + r) / g
        projector = (unit(8) + q) @ (unit(8) + s) / 4
        basis = projector[:, :2] / norm(projector[:, :2], axis=0)
        require_close(basis @ adj(basis), projector)
        columns = kron(basis, I)
        gap = kron(h - ground * unit(8), I)
        energies, vectors = np.linalg.eigh(gap)
        require_close(energies[:4])
        check(energies[4] > 0.01, "ground multiplicity")
        root = (vectors[:, 4:] * np.sqrt(energies[4:])) @ adj(vectors[:, 4:])
        v = kron(unit(8), auxiliary()) + sum(
            kron(spin(3, i, p), auxiliary()) for i in range(3) for p in P
        )
        v /= op(v)
        current = 1j * (v @ gap - gap @ v)
        ceiling = op(current)
        ceilings.append(ceiling)
        # At zero time the compressed current vanishes. Squaring the full
        # current first would retain excursions out of the ground space.
        require_close(adj(columns) @ current @ columns)
        check(
            op(adj(columns) @ current @ current @ columns) > 0.1,
            "squaring before compression must be distinguishable",
        )

        for u in (0, 1e-4, 0.03, 0.2, 0.7, 1.3, 3):
            state = expm(v, u) @ columns
            amp = root @ state
            speed = -1j * root @ v @ state
            power = adj(amp) @ speed + adj(speed) @ amp
            require_close(power, adj(state) @ current @ state)
            check(op(power) <= ceiling + 1e-12, "commutator ceiling")
            step = 1e-5
            plus = compressed_energy(v, columns, gap, u + step)
            minus = compressed_energy(v, columns, gap, u - step)
            difference = (plus - minus) / (2 * step)
            require_close(power, difference)
            residual = max(residual, np.max(abs(power - difference)))
            if u == 0.7:
                check(norm(power[:2, 2:]) > 1e-3, "coupling between ground vectors")
            entropy_test(power, adj(amp) @ amp, u, ceiling)
    check(min(ceilings) < 1 < max(ceilings), "ceilings on both sides of one")
    print(f"Ground compression OK, derivative residual {residual:.2g}")


if __name__ == "__main__":
    compression()
