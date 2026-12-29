"""Replay Mathew's edge spins and even Majorana charges (arXiv:2609.06104v1).

Run from this problem directory with Python 3.11+ and NumPy:
    python3 -B checks/physical.py

M = 4 and 6. States have one row per configuration of *all* battery spins
and one column per auxiliary basis vector in a fixed fermion parity sector.
Only the charging propagator is factored over the untouched spins. These are
finite numerical checks, not an optimization over all input states.
"""

from itertools import combinations, product
from math import cos, pi, sin, sqrt

import numpy as np


def check(actual, expected, label):
    """Reject shape changes and nonfinite results, including under python -O."""
    a, b = np.asarray(actual), np.asarray(expected)
    if a.shape != b.shape or not (np.isfinite(a).all() and np.isfinite(b).all()):
        raise ValueError(f"{label} has inconsistent shape or nonfinite values")
    error = np.max(np.abs(a - b))
    if error > 2e-11:
        raise ValueError(f"{label} failed with maximum error {error:g}")


def unit(v):
    norm = np.linalg.norm(v)
    if not np.isfinite(norm) or norm < 1e-10:
        raise ValueError("Empty or invalid projection")
    return v / norm


I = np.eye(2)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])


def auxiliary(m, parity):
    # Two fermion modes. For m=2 the fourth Majorana is a spectator.
    chi = np.kron(X, I)
    gammas = [np.kron(Y, I), np.kron(Z, X), np.kron(Z, Y)][:m]
    sector = np.eye(4)[:, np.diag(np.kron(Z, Z)) == parity]
    charges = []
    for gamma in gammas:
        full = 1j * chi @ gamma
        g = sector.T @ full @ sector
        check(full @ sector, sector @ g, "fixed parity")
        check(g, g.conj().T, "Hermitian charge")
        check(g @ g, I, "charge square")
        for h in charges:
            check(g @ h, -h @ g, "auxiliary anticommutation")
        charges.append(g)
    return charges


def signs(rows, mask):
    """Sign from the Z factors in a computational basis state."""
    result = np.ones(len(rows), dtype=np.int8)
    while mask:
        bit = mask & -mask
        result[(rows & bit) != 0] *= -1
        mask ^= bit
    return result


def pauli(rows, x, z):
    # Y = i X Z. Compute the Z phase on the source row before the bit flip.
    source = rows ^ x
    phase = 1j ** (x & z).bit_count() * signs(source, z)
    return lambda state: phase[:, None] * state[source]


class Battery:
    def __init__(self, m, parity):
        self.m = m
        self.G = auxiliary(m, parity)
        # Matched edges occupy the low m bits. All other spins remain explicit.
        vertices = range(2 * m)
        matching = [(2 * j, 2 * j + 1) for j in range(m)]
        edges = matching + [e for e in combinations(vertices, 2) if e not in matching]
        bit = {e: 1 << j for j, e in enumerate(edges)}
        self.rows = np.arange(1 << len(edges))
        self.stars, self.commuting = [], []
        for a in vertices:
            z = sum(bit[b, a] for b in vertices if b < a)
            x = sum(bit[a, b] for b in vertices if b > a)
            self.stars.append(pauli(self.rows, x, z))
            self.commuting.append(pauli(self.rows, x | z, 0))
        self.Y = [pauli(self.rows, 1 << i, 1 << i) for i in range(m)]

        # Independent dense construction of Eq. (17) on the active spins
        # and auxiliary only. Its largest matrix here is 16 by 16.
        self.active = np.zeros((2 << m, 2 << m), dtype=complex)
        for i, g in enumerate(self.G):
            y = np.kron(np.eye(1 << (m - i - 1)), np.kron(Y, np.eye(1 << i)))
            self.active += np.kron(y, g)
        self.eigenvalues, self.basis = np.linalg.eigh(self.active)
        check(abs(self.eigenvalues), np.full(2 << m, sqrt(m)), "charger norm")

    def H(self, v):
        return sum(star(v) for star in self.stars)

    def H_comm(self, v):
        return sum(star(v) for star in self.commuting)

    def C(self, v):
        # (A tensor G) on coefficient matrices acts as v -> A v G^T.
        return sum(y(v) @ g.T for y, g in zip(self.Y, self.G, strict=True))

    def B(self, j, v):
        yv = self.Y[j](v)
        return 1j * (self.stars[2 * j](yv) + self.stars[2 * j + 1](yv)) / sqrt(2)

    def S(self, j, v):
        return self.B(j, v) @ self.G[j].T

    def L(self, v):
        return sum(self.S(j, v) for j in range(self.m))

    def evolve(self, v, t):
        phase = np.exp(-1j * t * self.eigenvalues)
        propagator = (self.basis * phase) @ self.basis.conj().T
        return (v.reshape(-1, len(phase)) @ propagator.T).reshape(v.shape)


def dense_check(model):
    """At M=4 test the projected identity on the entire joint space."""
    m = model.m
    basis = np.eye(len(model.rows))
    h = np.kron(model.H(basis), I)
    hc = np.kron(model.H_comm(basis), I)
    c = np.kron(np.eye(len(basis) >> m), model.active)
    ell = sum(np.kron(model.B(j, basis), g) for j, g in enumerate(model.G))
    low = (np.eye(len(h)) - h / sqrt(2 * m)) / 2
    block = (np.eye(len(h)) - low) @ c @ low
    check(block.conj().T @ block / m, low @ ell @ ell @ low / m**2, "ground identity")
    for battery, peak in [(h, 2 * sqrt(2) * m), (hc, 4 * sqrt(m))]:
        spectrum = np.linalg.eigvalsh(1j * (c @ battery - battery @ c))
        check(spectrum[[0, -1]], [-peak, peak], "commutator extrema")


def dynamics(model, g, H, ground, rise):
    """Measure energy and signed power from the propagated full state."""
    speed = sqrt(model.m)
    check(np.vdot(g, g), 1, "normalization")
    check(H(g), ground * g, "ground state")
    powers = []
    for angle in (0, 0.37, pi / 4, pi / 2, 3 * pi / 4):
        v = model.evolve(g, angle / speed)
        hv = H(v)
        check(np.vdot(v, v), 1, "unitary evolution")
        check(np.vdot(v, hv), ground + rise * sin(angle) ** 2, "battery energy")
        # i<[C,H]> = -2 Im <Cv|Hv>. The sign reverses after the energy maximum.
        power = -2 * np.vdot(model.C(v), hv).imag
        check(power, speed * rise * sin(2 * angle), "signed charging power")
        powers.append(power)
    return max(powers)


def noncommuting(model, g, weight):
    m = model.m
    energy = sqrt(2 * m)
    cg = model.C(g)
    upper = (cg + model.H(cg) / energy) / 2
    check(np.vdot(upper, upper) / m, weight, "transition probability")
    lg = model.L(g)
    check(np.vdot(lg, lg) / m**2, weight, "second moment")
    return dynamics(model, g, model.H, -energy, 2 * energy * weight)


def product_states(model, b):
    # Project on the battery alone. For both m here there is just one pair.
    B = model.B
    b = unit(b - model.H(b) / sqrt(2 * model.m))
    b = unit(b + 1j * B(0, B(1, b)))
    check(1j * B(0, B(1, b)), b, "battery pair sign")
    # The first matching spin is entangled with the other battery spins.
    if not np.linalg.svd(b.reshape(-1, 2), compute_uv=False)[-1] > 1e-5:
        raise ValueError("Unexpected product inside the battery")
    values, vectors = np.linalg.eigh(1j * model.G[0] @ model.G[1])
    check(values, [-1, 1], "both auxiliary pair signs")
    opposite = b @ vectors[:, :1].T
    aligned = b @ vectors[:, 1:].T
    check(np.linalg.svd(opposite, compute_uv=False), [1, 0], "product across cut")
    return opposite, aligned


def sign_sectors(model, opposite, aligned):
    """Check all signs up to global reversal, including a one-sign defect."""
    m, S = model.m, model.S
    states = {}
    for relative in product((1, -1), repeat=m - 1):
        signs = (1,) + relative
        g = opposite if signs[1] == 1 else aligned
        if m == 3:
            g = unit(g + signs[2] * S(0, S(2, g)))
        e = S(0, g)
        check(model.H(g), -sqrt(2 * m) * g, "ground component")
        check(model.H(e), sqrt(2 * m) * e, "excited component")
        # (g +/- e)/sqrt(2) have opposite absolute sign patterns.
        for j, sign in enumerate(signs):
            check(S(j, g), sign * e, "forward sign")
            check(S(j, e), sign * g, "reverse sign")
        check(model.L(model.L(g)), sum(signs) ** 2 * g, "sign sector")
        states[signs] = g
    return states[(1,) * m], states[(1,) * (m - 1) + (-1,)]


def coherent_example(model):
    """A product above the odd ground bound. Neither Hamiltonian is changed."""
    b = np.zeros((len(model.rows), 1), complex)
    b[0, 0] = 1
    b = unit(b + 1j * model.B(0, model.B(1, b)))

    def tilted(x):
        return sum(
            c * (model.stars[2 * i](x) + model.stars[2 * i + 1](x))
            for i, c in enumerate([2, 2, 1])
        ) / sqrt(2)

    b = unit(b - tilted(b) / 3)
    check(tilted(b), -3 * b, "coherent battery choice")
    check(1j * model.B(0, model.B(1, b)), b, "coherent label")
    _, vectors = np.linalg.eigh(1j * model.G[0] @ model.G[1])
    state = b @ vectors[:, :1].T
    check(np.linalg.svd(state, compute_uv=False), [1, 0], "coherent product")
    check(np.vdot(state, model.H(state)), -5 * sqrt(2) / 3, "non-ground energy")
    v = model.evolve(state, pi / (4 * sqrt(3)))
    power = -2 * np.vdot(model.C(v), model.H(v)).imag
    check(power, 2 * sqrt(6), "coherent product power")
    if not 10 * sqrt(2) / 3 < power <= 4 * sqrt(2):
        raise ArithmeticError("Coherence should beat the odd ground ceiling only")
    print(f"M=6 arbitrary-energy product reaches {power:.9f}")


def replay(m, parity):
    model = Battery(m, parity)
    M = 2 * m
    H, C = model.H, model.C
    if m == 2:
        dense_check(model)
    rng = np.random.default_rng(1701)
    shape = (len(model.rows), 2)
    v = unit(rng.normal(size=shape) + 1j * rng.normal(size=shape))
    check(H(H(v)), M * v, "battery square")
    check(C(C(v)), m * v, "charger square")
    check(1j * (H(C(v)) - C(H(v))), 2 * sqrt(2) * model.L(v), "commutator")
    check(
        model.evolve(v, 0.31 / sqrt(m)),
        cos(0.31) * v - 1j * sin(0.31) * C(v) / sqrt(m),
        "charging propagator",
    )

    # All edge spins in |X = -1>. Each commuting star has odd degree.
    minus = signs(model.rows, len(model.rows) - 1)
    gc = unit(np.outer(minus, [1, 0]))
    check(model.H_comm(C(gc)), (4 - M) * C(gc), "commuting energy step")
    comparator = dynamics(model, gc, model.H_comm, -M, 4)
    check(comparator, 4 * sqrt(m), "commuting benchmark")

    opposite, aligned = product_states(model, v[:, :1])
    w = (m + 2 * (m // 2)) / m**2
    separable = noncommuting(model, opposite, w)
    # Negative control. Equal pair signs subtract instead of add.
    noncommuting(model, aligned, (m - 2) / m**2)

    optimum, defect = sign_sectors(model, opposite, aligned)
    if m == 3:
        check(np.linalg.svd(optimum, compute_uv=False), [1 / sqrt(2)] * 2, "one ebit")
        coherent_example(model)
        delta = 0.03125
        near = sqrt(1 - delta) * optimum + sqrt(delta) * defect
        noncommuting(model, near, 1 - 4 * (m - 1) * delta / m**2)
    full = noncommuting(model, optimum, 1)
    check(full, sqrt(2) * M, "unrestricted peak")
    check(separable / full, w, "separable fraction")
    check(full / (2 * sqrt(m)), sqrt(M), "ratio to q g ||C||")
    check(full / comparator, sqrt(M) / 2, "ratio to commuting peak")
    print(
        f"M={M} parity={parity:+d} spins={len(model.rows).bit_length() - 1} "
        f"w_sep={separable / full:.9f} peaks (sep, full, commuting) "
        f"{separable:.9f} {full:.9f} {comparator:.9f}"
    )


if __name__ == "__main__":
    with np.errstate(all="raise"):
        for pairs in (2, 3):
            for sector in (1, -1):
                replay(pairs, sector)
