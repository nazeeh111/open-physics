"""Finite tests of the signed Gibbs estimate for growing time windows."""

from math import log, pi, sqrt

import numpy as np
from time_power import I, P, Z, adj, kron, norm, op, require_close, spin

rng = np.random.default_rng(983767)


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def fourth(a):
    return norm(np.linalg.svd(a, compute_uv=False), 4)


def word(y, log_p, exponents):
    """Evaluate the ordered product in the comparison state's eigenbasis."""
    w = np.eye(len(y))
    for z in exponents:
        w = (w * np.exp(z * log_p)) @ y
    return w


def simplex(y, p, delta):
    log_p, q = np.log(p), p**0.25
    for n in (2, 3, 6):
        shifts = 1j * rng.uniform(-20, 20, n)
        vertex = np.eye(n)[0]
        for k in range(1, n):
            midpoint = (vertex + np.eye(n)[k]) / 2
            arcs = []
            for part in (shifts[:k], shifts[k:]):
                arc = q[:, None] * word(y, log_p, part) * q
                require(norm(arc) <= delta**0.75 * (1 + 1e-12), ("arc", n, k))
                arcs.append(arc)
            value = np.trace(word(y, log_p, midpoint + shifts))
            require_close(value, np.trace(arcs[0] @ arcs[1]), 1e-11 * delta**1.5)
        # Include both sides of max(t) = 1/2, even for the longest words.
        inner = rng.dirichlet(np.ones(n))
        for t in (vertex, inner, (inner + vertex) / 2, np.full(n, 1 / n)):
            value = abs(np.trace(word(y, log_p, t + shifts)))
            bound = delta ** (1 + min(0.5, 1 - max(t)))
            require(value <= bound * (1 + 1e-11), ("simplex", t, value, bound))


def signed(y, p, factors=None):
    """Use the smallest delta allowed by the four numerical hypotheses."""
    require_close(adj(y), y)
    require_close(p.sum(), 1)
    require(min(p) > 0 and op(y) <= 1 + 1e-12, "state or contraction")
    q = p**0.25
    mean = abs(p @ np.diag(y))
    right = norm(y * np.sqrt(p))
    middle = norm(q[:, None] * y * q)
    end = fourth(y * q)
    if factors is not None:
        x, z, cap = factors
        a = max(op(x), op(z))
        b = max(norm(x * np.sqrt(p)), norm(z * np.sqrt(p)))
        c = max(fourth(x * q), fourth(z * q))
        bounds = np.array([b**2, a * b, c**2, a * c]) / cap
        require(np.all([mean, right, middle, end] <= bounds * (1 + 1e-12)), "factors")
    delta = max(mean, right**2, middle ** (4 / 3), end ** (8 / 3))
    require(0 < delta < 1, ("delta", delta))
    simplex(y, p, delta)
    s = -log(delta) / 2
    for sign in (-1, 1):
        vals, basis = np.linalg.eigh(np.diag(np.log(p)) + sign * s * y)
        log_z = np.logaddexp.reduce(vals)
        require(log_z <= 3 * s * delta + 1e-13, ("partition", sign, delta, log_z))
        # Evaluate the maximizing mixed state and its relative entropy directly.
        w = np.exp(vals - log_z)
        rho = (basis * w) @ adj(basis)
        cost = w @ np.log(w) - np.diag(rho).real @ np.log(p)
        gain = np.trace(rho @ y).real
        require_close(sign * s * gain - cost, log_z, 1e-12)
        require(abs(gain) <= 3 * delta + cost / s + 1e-12, ("cost", gain, cost))
    return s, delta


def stress():
    # Real odd words cancel. A single imaginary shift aligns opposite signs
    # and attains the midpoint bound, including its constant.
    p = np.array([0.875, 1 / 16, 1 / 32, 1 / 32])
    y = np.diag([0, 1, -1, -1])
    _, delta = signed(y, p)
    t = np.array([0.5, 0.0, 0.5], complex)
    require_close(np.trace(word(y, np.log(p), t)))
    t[1] += 1j * pi / log(2)
    require_close(abs(np.trace(word(y, np.log(p), t))), delta**1.5, 1e-13)
    # A small off-diagonal coupling makes the measured exponential fail.
    for eps in (1e-3, 1e-6, 1e-9):
        p = np.array([1 - eps**2, eps**2])
        y = np.array([[0, sqrt(eps)], [sqrt(eps), 1 - eps]])
        s, delta = signed(y, p)
        # Mixed targets with vanishing cost still need the entropy term.
        t = sqrt(eps)
        rho = np.array([[1 - t, 0.5j * sqrt(t)], [-0.5j * sqrt(t), t]])
        w = np.linalg.eigvalsh(rho)
        cost = w @ np.log(w) - np.diag(rho).real @ np.log(p)
        gain = np.trace(rho @ y).real
        require(3 * delta < gain <= 3 * delta + cost / s, ("small cost", gain, cost))
        vals, basis = np.linalg.eigh(y)
        measured = p @ (abs(basis) ** 2) @ np.exp(s * vals)
        ratio = log(measured) / (3 * s * delta)
    require(cost < 0.002 and ratio > 100, ("measurement control", cost, ratio))
    print(
        f"Shifted midpoint saturated, cost {cost:.3g} nats, "
        f"measured log partition exceeds bound by {ratio:.1f}x"
    )


def battery():
    """Ising pair and one auxiliary qubit, with normalized one-site drives."""
    gap = np.eye(8) - kron(Z, Z, I)
    ground = np.eye(8)[:, [0, 1, 6, 7]]
    indefinite = 0
    for _ in range(8):
        v = np.zeros((8, 8), complex)
        for i in range(2):
            for pauli in P:
                b = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
                v += kron(spin(2, i, pauli), b + adj(b))
        v /= op(v)
        current = 1j * (v @ gap - gap @ v)
        cap = max(1, op(current))
        vals, basis = np.linalg.eigh(v)
        columns = adj(basis) @ ground
        current_v = adj(basis) @ current @ basis
        p = np.exp(-rng.uniform(0, 10, 4))
        p /= p.sum()  # full-rank separable mixture on the ground block
        for u in (1e-8, 0.35, 1, 2.3, 9, 40):
            h = min(u, 1)
            diff = (basis * np.expm1(-1j * u * vals)) @ columns
            state = ground + diff
            x = gap @ diff / (sqrt(2) * h)
            z = -1j * gap @ v @ state / sqrt(2)
            y = (adj(x) @ z + adj(z) @ x) / (2 * cap)
            require_close(2 * h * cap * y, adj(state) @ current @ state, 1e-12)
            # Average the full current in the drive basis, including zero gaps.
            half = u * (vals[:, None] - vals) / 2
            average = current_v * np.exp(1j * half) * np.sinc(half / pi)
            require_close(
                adj(columns) @ average @ columns, h**2 * adj(x) @ x / u, 1e-12
            )
            require(norm(y * p - p[:, None] * y) > 1e-8, "commuting comparison")
            signed(y, p, (x, z, cap))
            spectrum = np.linalg.eigvalsh(y)
            indefinite += int(spectrum[0] < -1e-4 and spectrum[-1] > 1e-4)
    require(indefinite >= 8, ("both signs", indefinite))
    print(f"48 noncommuting battery comparisons, {indefinite} indefinite powers")


if __name__ == "__main__":
    stress()
    battery()
