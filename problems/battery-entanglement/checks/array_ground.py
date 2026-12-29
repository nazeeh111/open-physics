"""Partial matchings, the ground space and the sector recurrence. Run with NumPy 2."""

from itertools import product
from math import sqrt

import numpy as np


def verify(cond, what):
    if not cond:
        raise AssertionError(what)


def close(x, y, what):
    err = np.max(np.abs(x - y), initial=0.0)
    verify(err < 5e-10, (what, err))


def radial(m, d):
    upper = np.diag([sqrt((n + 1) * (d - n) * (m - n)) for n in range(d)], 1)
    return upper + upper.T + np.diag(np.arange(d + 1) * 8)


def basis(m, sectors):
    return list(
        product(
            *[
                [s for s in range(1 << m) if s.bit_count() in (q, q + 1)]
                for q in sectors
            ]
        )
    )


def matrix(m, sectors, cost):
    states = basis(m, sectors)
    lookup = {x: i for i, x in enumerate(states)}
    h = np.zeros((len(states), len(states)))
    for j, x in enumerate(states):
        prev = 0
        h[j, j] = cost * sum(s.bit_count() for s in x)
        for a, (mask, q) in enumerate(zip(x, sectors)):
            if mask.bit_count() == q:
                for i in range(m):
                    bit = 1 << i
                    if bit & mask:
                        continue
                    y = x[:a] + (mask | bit,) + x[a + 1 :]
                    k = lookup[y]
                    odd = ((prev & bit) != 0) + (mask & (bit - 1)).bit_count()
                    h[j, k] = h[k, j] = (-1) ** odd
            prev ^= mask
    return h


def sweep(m, d):
    ground = np.linalg.eigvalsh(radial(m, d))[0]
    count = 0
    dimensions = 0
    for q in product(range(-1, m + 1), repeat=d):
        h = matrix(m, q, 8)
        dimensions += len(h)
        count += 1
        test = np.linalg.eigvalsh(h)[0]
        verify(test >= ground - 2e-10, (q, test, ground))
        if q == (0,) * d:
            close(test, ground, "attained")
    verify(dimensions == 2 ** (d * (m + 1)), "missing sectors")
    print("all signed-spin sectors", d, m, count, dimensions, ground)


def majoranas(n):
    one = np.eye(2)
    x = np.array([[0, 1], [1, 0]])
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    for k in range(n):
        out = np.eye(1)
        for j in range((n + 1) // 2):
            axis = z if j < k // 2 else one
            if j == k // 2:
                axis = (x, y)[k % 2]
            out = np.kron(out, axis)
        yield out


def register_checks():
    d = m = 2
    g = list(majoranas(m + d))
    words = [1j * g[a] @ g[d + i] for a in range(d) for i in range(m)]
    size = len(g[0])
    parity_tests = 0
    for signs in product((-1, 1), repeat=d * m):
        p = [s * w for s, w in zip(signs, words)]
        pu = []
        for mask in range(1 << (d * m)):
            u = np.eye(size, dtype=complex)
            for i, w in enumerate(p):
                if mask & (1 << i):
                    u = u @ w
            pu.append(u)
        for mask, u in enumerate(pu):
            for j, w in enumerate(p):
                if mask & (1 << j):
                    continue
                a, i = divmod(j, m)
                exp = sum(
                    ((mask >> l) & 1) for l in range(j) if l // m == a or l % m == i
                )
                close(w @ u, (-1) ** exp * pu[mask | (1 << j)], "gauge")
                parity_tests += 1
    print("all 16 sign choices, tested ordered-product insertions", parity_tests)


def commutator_checks():
    d = m = 2
    g = list(majoranas(d + m))
    gamma, xi = g[:d], g[d:]
    zero = np.zeros((1 << (d * m + d),) * 2)
    spin = []
    for k in range(d * m + d):
        lowering = zero.copy()
        for j in range(len(zero)):
            if j & (1 << k):
                lowering[j ^ (1 << k), j] = 1
        spin.append(lowering)
    a = [spin[j * m : (j + 1) * m] for j in range(d)]
    b = spin[d * m :]
    f = [np.kron(b[j], gamma[j]) for j in range(d)]
    B = [sum(np.kron(a[j][i], xi[i]) for i in range(m)) for j in range(d)]
    Q = [sum(np.kron(b[j] @ a[j][i], gamma[j]) for j in range(d)) for i in range(m)]
    low = sum(
        np.kron(b[j] @ a[j][i], 1j * gamma[j] @ xi[i])
        for j in range(d)
        for i in range(m)
    )
    close(low, -1j * sum(A @ F for A, F in zip(B, f)), "row phase")
    close(
        low,
        -1j * sum(np.kron(np.eye(len(zero)), x) @ q for x, q in zip(xi, Q)),
        "column phase",
    )
    h = [b0.T @ b0 for b0 in b]
    N = [[ai.T @ ai for ai in row] for row in a]
    diag = m * (d * np.eye(len(zero)) - sum(h))
    diag += 2 * sum(h0 @ sum(row) for h0, row in zip(h, N))
    expected = np.kron(diag, np.eye(len(g[0]))).astype(complex)
    expected -= sum(A.conj().T @ A for A in B)
    expected -= 2 * sum(q.conj().T @ q for q in Q)
    close(low @ low.conj().T - low.conj().T @ low, expected, "commutator")
    for i, q in enumerate(Q):
        close(q @ q, 0, "column nilpotence")
        W = sum((2 * h[j] - np.eye(len(zero))) @ N[j][i] for j in range(d))
        rhs = np.kron(d * np.eye(len(zero)) - sum(h) + W, np.eye(len(g[0])))
        close(q.conj().T @ q + q @ q.conj().T, rhs, "column anticommutator")
    print("Majorana row and column operator identities in dimension", len(low))


def actual_ratio():
    d, m = 2, 40
    # Size-matched ground sector. Split by occupied rows.
    empty_to_one = np.ones((2 * m, 1))
    one_to_two = np.zeros((m * m, 2 * m))
    for i, j in product(range(m), repeat=2):
        one_to_two[i * m + j, i] = -1 if i == j else 1
        one_to_two[i * m + j, m + j] = 1
    p = radial(m, d)
    close(np.linalg.norm(empty_to_one), p[0, 1], "n=0")
    close(np.linalg.norm(one_to_two, 2), p[1, 2], "n=1")
    v = np.ones(2 * m) / sqrt(2 * m)
    w = (1 - np.eye(m)).flatten() / sqrt(m * (m - 1))
    close(one_to_two @ v, p[1, 2] * w, "duplicate cancellation")
    close(one_to_two.T @ w, p[1, 2] * v, "reverse")
    print("d/m = 1/20, both raising norms and duplicate cancellation pass")


def scalar_checks():
    count = 0
    for m in range(20, 2401):
        d = m // 20
        for n in range(d):
            D, M = d - n + 1, m - n + 1
            p = (d - n) * (n + 1) * (m - n)
            prev = n * D * M
            verify(p == prev - n * M + m * (d - n) - 2 * n * D + 2 * n, "p")
            verify(3 * (n + 1) * D <= M * (D - 1), "defect sign")
            verify((n + 1) ** 2 <= p, "square root")
            count += 1
    print("integer recurrence checks at d=floor(m/20)", count)


if __name__ == "__main__":
    register_checks()
    commutator_checks()
    actual_ratio()
    scalar_checks()
    for mm, dd in [(2, 2), (3, 2), (4, 2), (3, 3)]:
        sweep(mm, dd)
    better = np.linalg.eigvalsh(matrix(4, (1, 1), 0))[0]
    radial_energy = np.linalg.eigvalsh(matrix(4, (0, 0), 0))[0]
    verify(better < radial_energy - 0.1, "negative control, omitted penalty")
    print("without the penalty, m=4, d=2", better, "<", radial_energy)
