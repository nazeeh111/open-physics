"""Test the weighted theorem with explicit states and direct matrix operations.

Uses the small battery with Jordan-Wigner strings in the paper, including
a spectator energy component s<1. No optimization tool or matrix exponential
library is used. The cost curve is checked against a quantum relative entropy.
"""

from itertools import product
from math import log, pi, sqrt

import numpy as np
from clock import I, X, Y, Z, at, near, propagator, tensor
from cost import Model, require


def unit(v):
    n = np.linalg.norm(v)
    require(n > 1e-10, "empty projection")
    return v / n


def state(rng, dimension):
    return unit(rng.normal(size=dimension) + 1j * rng.normal(size=dimension))


def majoranas(n):
    ops = []
    for i in range(n // 2):
        for p in (X, Y):
            ops.append(tensor(*([Z] * i + [p] + [I] * (n // 2 - i - 1))))
    if n % 2:
        ops.append(tensor(*([Z] * (n // 2))))
    return ops


def partial_transpose(a, d):
    e = len(a) // d
    return a.reshape(d, e, d, e).transpose(0, 3, 2, 1).reshape(a.shape)


def density(v):
    return np.outer(v, v.conj())


def entropy(p):
    return -sum(x * log(x) for x in p if x > 1e-13)


def hermitian_function(a, func):
    vals, vec = np.linalg.eigh(a)
    return (vec * func(vals)) @ vec.conj().T


def relative_entropy(rho, sigma):
    def trace_log(a):
        vals, vec = np.linalg.eigh(a)
        positive = vals > 1e-10
        diag = np.diag(vec.conj().T @ rho @ vec).real
        near(sum(diag[positive]), 1.0, "support")
        return diag[positive] @ np.log(vals[positive])

    return trace_log(rho) - trace_log(sigma)


def setup(weights, strength):
    m = len(weights)
    a = np.array(weights) / sum(weights)
    g = majoranas(m)
    d, e = 2**m, len(g[0])
    flip = [at(m, i, Z) for i in range(m)]
    r = [tensor(*([Z] * j + [X] + [I] * (m - j - 1))) for j in range(m)]
    b = [1j * z @ p for z, p in zip(r, flip)]
    battery = strength * sum(sqrt(x) * y for x, y in zip(a, r))
    battery += sqrt(1 - strength**2) * tensor(*([Z] * m))
    V = sum(sqrt(x) * tensor(y, z) for x, y, z in zip(a, flip, g))
    B = tensor(battery, np.eye(e))
    signs = [tensor(x, y) for x, y in zip(b, g)]
    K = sum(z * x for z, x in zip(a, signs))
    near(B @ B, np.eye(d * e), "B square")
    near(V @ V, np.eye(d * e), "V square")
    near(1j * (B @ V - V @ B), 2 * strength * K, "off-diagonal block")
    near(K @ K, (K @ K).conj().T, "Hermitian square")
    return battery, b, g, B, V, signs, K


def paired(rng, battery, b, g):
    q = state(rng, len(battery))
    h = unit(q - battery @ q)
    aux = state(rng, len(g[0]))
    for i in range(1, len(g), 2):
        h = unit(h + 1j * b[i - 1] @ b[i] @ h)
        aux = unit(aux - 1j * g[i - 1] @ g[i] @ aux)
    return tensor(h, aux)


def projected(p, signs):
    # A resolution into relative sign sectors. Global reversal is unobserved.
    vectors, patterns = [], []
    for labels in product((1, -1), repeat=(len(signs) - 1) // 2):
        f = p.copy()
        for i, x in enumerate(labels, 1):
            f = (f + x * signs[0] @ signs[2 * i] @ f) / 2
        near(np.linalg.norm(f) ** 2, 1 / 2 ** len(labels), "paired probabilities")
        vectors.append(unit(f))
        patterns.append((1,) + labels)
    basis = np.array(vectors).T
    near(basis.conj().T @ basis, np.eye(len(vectors)), "orthogonal sectors")
    return basis, patterns


def dephased(vector, signs):
    rho = density(vector)
    for u in signs[1:]:
        joint = signs[0] @ u
        rho = (rho + joint @ rho @ joint.conj().T) / 2
    return rho


def trial(weights, strength, rng):
    model = Model(weights)
    m = len(weights)
    battery, b, g, B, V, signs, K = setup(weights, strength)
    d = len(battery)
    W = K @ K
    a = np.array(weights) / sum(weights)
    p = paired(rng, battery, b, g)
    basis, patterns = projected(p, signs)
    mult = len(patterns)
    sigma = dephased(p, signs)
    near(sigma, basis @ basis.conj().T / mult, "separable twirl")
    near(np.vdot(p, W @ p), float(model.floor), "weighted product")
    near(B @ basis, -basis, "ground sector")
    squares = np.array(
        [sum(a[i] * pattern[i // 2] for i in range(m)) ** 2 for pattern in patterns]
    )
    near(W @ basis, basis * squares, "sign labels")
    near(np.linalg.eigvalsh(K)[[0, -1]], [-1, 1], "signed extremes")
    near(
        partial_transpose(W, d),
        2 * sum(a * a) * np.eye(len(W))
        - np.linalg.matrix_power(partial_transpose(K, d), 2),
        "transpose square",
    )
    near(
        np.linalg.svd(basis[:, 0].reshape(d, -1), compute_uv=False)[:mult],
        np.ones(mult) / sqrt(mult),
        "Schmidt singular values",
    )
    t = 0.61 * m
    hyper = hermitian_function(K, lambda x: np.cosh(t * x))
    tr_bound = np.sqrt(np.prod(np.cosh(2 * t * a)))
    require(
        np.linalg.norm(partial_transpose(hyper, d), 2) <= tr_bound + 1e-8, "cosh PT"
    )
    raw = hermitian_function(K, lambda x: np.exp(t * x))
    require(
        np.linalg.norm(partial_transpose(raw, d), 2) <= sqrt(2) * tr_bound + 1e-8,
        "input PT",
    )
    for _ in range(15):
        q = state(rng, d)
        s = tensor(unit(q - battery @ q), state(rng, len(g[0])))
        require(
            np.vdot(s, W @ s).real <= float(model.floor) + 1e-10,
            "random product ceiling",
        )

    # The generalized battery has gap 2, c=1. Check time evolution independently.
    _, evolve = propagator(V)
    evolved = np.column_stack([evolve(v, pi / 4) for v in basis.T])
    power = 1j * (V @ B - B @ V)
    near(
        np.diag(evolved.conj().T @ power @ evolved),
        2 * strength**2 * squares,
        "peak fraction contains the square of s",
    )
    if strength < 1:
        require(
            abs(np.linalg.norm(power, 2) - 2 * strength**2) > 0.05, "commutator control"
        )

    target = float(model.floor) + (1 - float(model.floor)) * 0.53
    result = model.at(target)
    lam = result.tilt
    # Exponentiate W before multiplying by the comparison. This deliberately
    # does not call the classical probability routine for the tilted state.
    tilted = hermitian_function(W, lambda x: np.exp(lam * x)) @ sigma
    rho = tilted / np.trace(tilted)
    near(rho, rho.conj().T, "ground tilt is positive Hermitian")
    near(B @ rho, -rho, "tilt remains in ground space")
    near(np.trace(rho @ W), target, "target from matrix tilt")
    near(relative_entropy(rho, sigma) / log(2), result.upper, "matrix relative entropy")
    near(np.linalg.norm(partial_transpose(mult * rho, d), 2), 1.0, "matching converse")
    probabilities = np.exp(lam * (squares - 1))
    probabilities /= sum(probabilities)
    near(rho, (basis * probabilities) @ basis.conj().T, "explicit optimizer")
    near(log(mult) - entropy(probabilities), result.upper * log(2), "Shannon formula")
    transposed = np.linalg.eigvalsh(
        partial_transpose(hermitian_function(W, lambda x: np.exp(lam * x)), d)
    )
    scale = np.mean(np.exp(lam * squares))
    require(max(abs(transposed)) <= sqrt(2) * scale + 1e-9, "half-bit bound")
    if m % 2 == 0 and weights[::2] == weights[1::2]:
        near(max(abs(transposed)), scale, "paired equality")
    # The pure vector needs a relative phase. Adding amplitudes without
    # correcting their phase would even give the wrong normalization.
    eta = 0.53
    psi = sqrt(1 - eta) * p + 1j * sqrt(eta) * basis[:, 0]
    near(np.vdot(psi, psi), 1.0, "coherent superposition norm")
    near(np.vdot(psi, W @ psi), target, "pure target")
    vals = np.linalg.svd(psi.reshape(d, -1), compute_uv=False) ** 2
    theory = np.full(mult, eta / mult)
    theory[0] += 1 - eta
    near(entropy(vals), entropy(theory), "pure entropy formula")
    if mult > 1:
        bad = sqrt(1 - eta) * p + sqrt(eta) * basis[:, 0]
        require(np.linalg.norm(bad) > 1.01, "relative phase negative control")
    print(
        f"weights={weights} s={strength:g} product={model.floor} "
        f"target={target:.6f} comparison cost={result.upper:.9f} bits"
    )


def skew_dilation(rng):
    # Direct check of the sharp coherent product bound in Appendix A.
    for n in (2, 3, 4):
        r, b = majoranas(2 * n)[::2], majoranas(2 * n)[1::2]
        aux = majoranas(n)
        for repetition in range(16):
            v = state(rng, len(aux[0]))
            means = np.array([np.vdot(v, g @ v).real for g in aux])
            cov = np.array(
                [[np.vdot(v, 1j * g @ h @ v).real for h in aux] for g in aux]
            )
            j = np.zeros((n + 1, n + 1))
            j[0, 1:], j[1:, 0], j[1:, 1:] = means, -means, cov
            near(j + j.T, np.zeros_like(j), "skew compression")
            root = hermitian_function(
                np.eye(n + 1) + j @ j, lambda x: np.sqrt(np.maximum(x, 0))
            )
            ortho = np.block([[j, root], [-root, -j]])
            near(ortho.T @ ortho, np.eye(2 * n + 2), "skew dilation", 5e-8)
            angle = 0.13 + repetition * 0.23
            y = [-1j * a @ c for a, c in zip(r, b)]
            T = np.sin(angle) * (
                sum(r)
                + sum(cov[i, h] * y[i] @ b[h] for i in range(n) for h in range(n))
            )
            T += np.cos(angle) * sqrt(n) * sum(z * x for z, x in zip(means, b))
            require(np.linalg.norm(T, 2) <= 2 * sqrt(n) + 1e-10, "coherent ceiling")
            # Compare to the actual time-evolved first moment on every
            # battery basis vector at once.
            V = sum(tensor(a, c) for a, c in zip(y, aux)) / sqrt(n)
            K = sum(tensor(a, c) for a, c in zip(b, aux)) / n
            isometry = np.kron(np.eye(2**n), v[:, None])
            U = np.cos(angle / 2) * np.eye(len(V)) - 1j * np.sin(angle / 2) * V
            M = U @ isometry
            near(T, n * sqrt(n) * M.conj().T @ K @ M, "coherent power matrix")
        # Check the noncommuting terms in the square identity.
        if n % 2 == 0:
            q = np.linalg.qr(rng.normal(size=(n, n)))[0]
            u = q @ np.kron(np.eye(n // 2), [[0, 1], [-1, 0]]) @ q.T
            ell = np.einsum("ij,jkl->ikl", u, np.array(b))
            z = -1j * np.array(r) @ ell
            coeff = rng.normal(size=n)
            x = sum(t * (a + f @ g) for t, a, f, g in zip(coeff, r, y, ell))
            rhs = 2 * (coeff @ coeff) * np.eye(len(x)) - 2 * sum(
                coeff[i] * coeff[h] * (u[i, h] + 1j * (i == h)) * y[i] @ z[h]
                for i in range(n)
                for h in range(n)
            )
            near(x @ x, rhs, "coherent square")


if __name__ == "__main__":
    rng = np.random.default_rng(19654)
    for weights, strength in [([1] * m, 1.0) for m in range(2, 6)] + [
        ([5, 5, 1, 1], 0.8),
        ([9, 5, 3], 0.6),
        ([9, 6, 4, 3, 2], 0.95),
        ([4, 1, 1, 1, 1], 1.0),
    ]:
        trial(weights, strength, rng)
    skew_dilation(rng)
    print(
        "OK. Weighted states, mixed and pure costs, off-diagonal dynamics, transposes."
    )
