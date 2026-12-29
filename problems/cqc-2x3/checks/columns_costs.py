"""Numerical diagnostics for Sections 4 and 5 of the three-column paper.

This check starts from density matrices. It computes each cost in its
own eigenbasis and integrates on the interval with Gauss--Legendre
quadrature. It does not use the analytic expressions for the resulting
moments or the Lean certificate programs. Floating point only.
"""

from collections import Counter

import numpy as N
from numpy.linalg import eigh, eigvalsh, norm, qr
from numpy.polynomial.legendre import leggauss

rng = N.random.default_rng(29172633)
s, wt = leggauss(56)
wt /= 2
kron = N.kron
eye = N.eye(3)
H = N.array([[1.0, 1.0], [1.0, -1.0]]) / N.sqrt(2)
F = N.exp(2j * N.pi / 3 * N.outer(N.arange(3), N.arange(3))) / N.sqrt(3)
A = kron(H, eye)
c = Counter()
product_errors = []
nonproduct_reserves = []


def star(v):
    return v.conj().T


def complex_draw(n):
    return rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))


def rand(n):
    return qr(complex_draw(n))[0]


def check(v, name):
    if not N.all(v):
        raise ValueError(name)
    c[name] += 1


def eq(a, b, n):
    check(norm(a - b) <= 1.0e-9 * (1 + norm(a) + norm(b)), n)


def le(a, b, n):
    check(a <= b + 1.0e-9 * (1 + abs(a) + abs(b)), n)


def tr(a):
    return a.trace().real


def info(p):
    p = N.array(p).reshape(-1)
    check(min(p) > 0.0, "strict support")
    return -p @ N.log(p)


def S(m):
    return info(eigvalsh(m))


def power(m, r):
    e, v = eigh(m)
    return (v * e**r) @ star(v)


def tab(M, Q, product):
    proj = kron(N.eye(2), Q)
    p = N.diag(star(proj) @ M @ proj).real.reshape(2, 3)
    a, b = p.sum(1), p.sum(0)
    if product:
        eq(p, N.outer(a, b), "product table")
    u = (p[0] - p[1]) / b
    z = a[0] - a[1]
    v = u - z
    return z, (Q * v) @ star(Q), b @ (v * v), info(a) + info(b) - info(p)


def sym(a, b):
    return (a @ b + b @ a) / 2


def comm(a, b):
    return a @ b - b @ a


def test(M, Q, R, mub, product):
    z, V, b2, iz = tab(M, Q, product)
    x, U, a2, ix = tab(A @ M @ A, R, product)
    alpha = N.trace(M.reshape(2, 3, 2, 3), axis1=1, axis2=3)
    tau = M[:3, :3] + M[3:, 3:]
    T = power(tau, 0.5)
    D = M[:3, :3] - M[3:, 3:]
    W = 2 * M[:3, 3:]

    def E(a):
        return tr(tau @ a)

    eq(tr(W), x, "X score")
    eq(tr(D), z, "Z score")
    le(max(abs(x), abs(z)), 0.2, "square of means")
    eq(E(V @ V), b2, "Z variance")
    eq(E(U @ U), a2, "X variance")
    eq(E(V), 0.0, "centered Z")
    eq(E(U), 0.0, "centered X")
    g = S(tau) + S(alpha) - S(M) - ix - iz
    r = x * x * b2 + z * z * a2
    if product:
        # All three informations are exactly zero before rounding.
        eq(M, kron(alpha, tau), "product factorization")
        err = max(abs(g), abs(ix), abs(iz), abs(a2), abs(b2))
        product_errors.append(err)
        check(err < 1.0e-13, "product equality")
    elif mub:
        # No tolerance is applied to the final sign for these test cases.
        margin = g - r / 4000
        check(margin > 0, "strict regional slack")
        nonproduct_reserves.append(margin)
    d = norm(comm(U, T))
    e = norm(comm(V, T))
    u, j = eigh(tau)
    # The logarithmic mean acts diagonally on matrix units of tau.
    omega = (
        u[:, None, None] ** ((1 + s[None, None, :]) / 2)
        * u[None, :, None] ** ((1 - s[None, None, :]) / 2)
    ) @ wt
    L = (abs(star(j) @ D @ j) ** 2 / omega).sum() - b2 - z * z
    b, v = eigh(tau + D)
    a, h = eigh(tau - D)
    J = complex_draw(3)
    J = (J + star(J)) / 2
    ell = 3 * (s * s / (1 + s * z)) @ wt
    P = sym(U, V)
    U1 = U + ell * x * eye

    def bound(J):
        K = sym(U1, J)
        lhs = 2 * (E(sym(V, K)) + z * E(sym(U, J)))
        return lhs - 60 / 17 * E(J @ J) - E(K @ K)

    VJ = star(v) @ J @ h
    # Left eigenvectors of tau+D and right eigenvectors of tau-D
    # diagonalize the positive operator S_s. The last index selects s.
    both = b[:, None, None] * (1 + s) / 2 + a[None, :, None] * (1 - s) / 2
    C = (star(v) @ U @ h)[:, :, None] + (star(v) @ h)[:, :, None] * W.trace() / (
        1 + s * z
    )
    B = (star(v) @ W @ h)[:, :, None] - C * both
    f = (abs(B) ** 2 / both).sum(axis=(0, 1)) @ wt
    le(e**2, 3 * L, "commutator")
    le(0.98 * L + 0.85 * f, 2 * g + 0.5 * r, "two loss estimate")
    le(0, L, "label cost")
    le(0, f, "off-diagonal cost")
    eq(
        -3 * (VJ.conj()[:, :, None] * B).real.sum(axis=(0, 1)) @ (wt * s),
        tr(D @ sym(U1, J)) - ell * x * z * E(J),
        "odd moment",
    )
    le(bound(J), L + f, "general variational test")
    le(bound(P / 20), L + f, "selected test")
    p = norm(P @ T)
    m = E(sym(V, sym(U, P)))
    K = comm(P, V)
    eq(4 * (m - p * p), tr(star(comm(U, T)) @ (K @ T + T @ K)), "trace identity")
    le(0.875 * p * p, m + 6 * d * d + e * e / 8, "lower estimate")
    le(norm(sym(U1, P) @ T) ** 2, 6 * p * p + 2.25 * d * d, "upper estimate")
    le(p * p / 400, g + r, "Jordan bound")
    if mub:
        Z = star(R) @ V @ R
        nu = Z[0, 0].real
        q = abs(Z[0, 1])
        eq(abs(Z), q * (1 - eye) + abs(nu) * eye, "equal moduli")
        le(b2 + nu * nu, 4 * q * q, "radius")
        le(q * q * a2, 3 * (12 * p + 33 * q * d) ** 2, "column step")
        # Compare the unscaled entropy gap to avoid magnifying cancellation.
        le(a2 * b2 / (1200**2), g + r, "closed square")
        le(r / 4000, g, "regional comparison")
        le(1.0e-10 * ix * iz, g * N.log(2), "bits")
        if abs(x) + abs(z) < 1.0e-10:
            le(4.0e-7 * ix * iz, g * N.log(2), "fair bits")


def density(x, z, product):
    y = rng.uniform(-0.78, 0.78)
    alpha = 0.5 * N.array([[1 + z, x + 1j * y], [x - 1j * y, 1 - z]])
    if product:
        V = rand(3)
        tau = (V * N.array([0.1, 0.3, 0.6])) @ star(V)
        return kron(alpha, tau)
    # Normalize the first marginal by a congruence, then impose alpha.
    C = complex_draw(6)
    M = C @ star(C) + 0.1 * N.eye(6)
    first = N.trace(M.reshape(2, 3, 2, 3), axis1=1, axis2=3)
    G = kron(power(alpha, 0.5) @ power(first, -0.5), eye)
    return G @ M @ star(G)


def main():
    for idx in range(128):
        x, z = [
            (0.0, 0.0),
            (0.2, 0.2),
            (-0.2, 0.2),
            (-0.2, -0.2),
            (0.0, -0.2),
            (0.2, 0.0),
            (0.05, 0.1234),
            rng.uniform(-0.2, 0.2, 2),
        ][idx % 8]
        M = density(x, z, idx < 16)
        eq(tr(M), 1.0, "trace")
        check(eigvalsh(M)[0] > 0.0, "positive")
        Q = rand(3)
        R = Q @ N.diag(N.exp(1j * rng.uniform(size=3))) @ F
        eq(abs(star(Q) @ R) ** 2, N.ones((3, 3)) / 3, "bases")
        test(M, Q, R, True, idx < 16)
        test(A @ M @ A, R, Q, True, idx < 16)
        # The tests through (13) allow arbitrary projective bases on Bob.
        test(M, Q, Q, False, idx < 16)
        test(M, Q, rand(3), False, idx < 16)
    check(c["trace identity"] == 512 and c["fair bits"] == 32, "coverage")
    check(len(product_errors) == 64 and len(nonproduct_reserves) == 224, "partition")
    print("Maximum absolute error for a product input", max(product_errors))
    print("Smallest observed excess over r/4000 in nats", min(nonproduct_reserves))
    print(
        "128 complex states, including 16 products. Both orders and two additional Bob frames."
    )
    print(dict(c))


if __name__ == "__main__":
    main()
