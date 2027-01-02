"""Verify the Bell decomposition, pruning and independent bias on non-isometric encoders."""

from math import log2, sqrt

import numpy as np

if not __debug__:
    raise SystemExit("Run this checker with assertions enabled.")


def randiso(n, m, rng):
    X = rng.normal(size=(n, m)) + 1j * rng.normal(size=(n, m))
    return np.linalg.qr(X, mode="reduced")[0]


def run(n, m, k, J, rng):
    N = 2**n
    A = rng.choice(N, size=int(rng.integers(1, N + 1)), replace=False)
    V = randiso(k * N, m, rng).reshape(k, N, m)
    W = randiso(J * m, N, rng).reshape(J, m, N)
    # label x, physical output y, both discarded indices
    U = np.einsum("ixl,jly->xyij", V, W)
    q = (abs(U) ** 2).sum(axis=(2, 3))
    assert np.allclose(q.sum(axis=0), 1)
    p = rng.exponential(size=(N, N))
    p /= p.sum()
    P = p.sum(axis=1)
    cond = p / P[:, None]
    chars = np.array(
        [[(-1) ** ((x & z).bit_count()) for z in range(N)] for x in range(N)]
    )
    F = 0.0
    for s in range(N):
        for z in range(N):
            E = np.zeros((N, N), complex)
            E[A ^ s, A] = chars[A, z]
            direct = np.array([[np.trace(w @ E @ v) for w in W] for v in V])
            compressed = np.einsum("x,xij->ij", chars[A, z], U[A, A ^ s])
            assert np.allclose(compressed, direct)
            F += p[s, z] * (abs(direct) ** 2).sum() / m**2
    R = max(1, len(A) / m)
    t = F / (4 * R**2)
    d = np.array([sum(P[s] * q[a, a ^ s] for s in range(N)) for a in A])
    S = A[d >= t]
    assert len(S) >= m * sqrt(F) / 2 - 1e-12
    X = np.bincount((S[:, None] ^ S[None, :]).ravel(), minlength=N) / len(S) ** 2
    Z = np.array(
        [
            sum(P[s] * np.dot(cond[s], cond[s, np.arange(N) ^ z]) for s in range(N))
            for z in range(N)
        ]
    )
    bias = X @ chars @ Z
    assert abs(bias - (P @ ((cond @ chars) ** 2) @ X)) < 1e-11
    assert t**2 <= bias + 1e-12
    for a in S:
        assert np.dot(P, q[a, np.arange(N) ^ a] >= t / 2) >= t / 2 - 1e-12
    # For every coordinate subspace, check the difference-law and list-count reductions.
    for d0 in range(n + 1):
        d = 2**d0
        rows = np.bincount(S // d, minlength=N // d)
        assert rows.max() / len(S) + 1e-12 >= X.reshape(-1, d).sum(axis=1).max()
        assert (
            P @ cond.reshape(N, -1, d).sum(axis=1).max(axis=1)
        ) + 1e-12 >= Z.reshape(-1, d).sum(axis=0).max()
        A1 = S[S // d == np.argmax(rows)]
        L = q >= t / 2
        r = np.array([np.mean(L[A1, A1 ^ s]) for s in range(N)])
        for base in range(0, N, d):
            lhs = sum(r[base : base + d])
            block = np.arange(base, base + d) ^ A1[0]
            rhs = L[A1[:, None], block[None, :]].sum() / len(A1)
            assert abs(lhs - rhs) < 1e-11


def entropy(p):
    p = np.array(p)
    p = p[p > 1.0e-13]
    return float(-np.sum(p * np.log2(p)))


def h(p):
    return entropy([p, 1 - p])


def check(n, rng, kind):
    d = 1 << n
    V = np.arange(d)
    signs = np.array(
        [[(-1) ** ((x & z).bit_count()) for x in range(d)] for z in range(d)]
    )
    p = rng.uniform(0.5, 1.5, size=(d, d))
    if kind == 1:
        p[1:, :] *= 1.0e-4
    if kind == 2:
        p *= V[:, None] == (3 * V[None, :] % d)
    if kind == 3:
        p *= (V[:, None] == (3 * V[None, :] % d)) + 1.0e-6
    p /= p.sum()
    # rows are phase labels, columns are shifts
    isometry = np.zeros((d, d * d, d), complex)
    for x in range(d):
        for z in range(d):
            isometry[V ^ x, z * d + x, V] = np.sqrt(p[z, x]) * signs[z]

    def outputs(rho):
        v = isometry.reshape(-1, d)
        W = (v @ rho @ v.T.conj()).reshape(d, d * d, d, d * d)
        return np.trace(W, axis1=1, axis2=3), np.trace(W, axis1=0, axis2=2)

    pure = np.zeros((d, d))
    pure[0, 0] = 1
    E0 = outputs(pure)[1]
    M = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    rho = M @ M.T.conj()
    rho /= np.trace(rho)
    if kind == 0:
        rho = 0.94 * pure + 0.06 * rho
    B, E = outputs(rho)
    dist = np.abs(np.linalg.eigvalsh(E - E0)).sum() / 2
    pi = p.sum(axis=0)
    u = 1 - (((p.T @ signs) ** 2) / pi[:, None]).sum(axis=0)
    assert np.real(u @ np.diag(rho)) <= dist + 1.0e-11
    assert dist <= 0.5
    eta = max(2 * dist, sqrt(dist), 1.0e-6)
    H = {0}
    F = []
    for i in range(d):
        if u[i] <= eta and i not in H:
            F.append(i)
            H |= {x ^ i for x in H}
    rank = len(F)
    avg = np.diag([float(x in H) / len(H) for x in range(d)])
    B1, E1 = outputs(avg)

    def Ic(B, E):
        return entropy(np.linalg.eigvalsh(B)) - entropy(np.linalg.eigvalsh(E))

    sprob = np.zeros(d)
    classes = np.zeros((d, d))
    for x in range(d):
        sprob[min(x ^ b for b in H)] += pi[x]
        for z in range(d):
            hbits = sum(((z & b).bit_count() % 2) << k for k, b in enumerate(F))
            classes[x, hbits] += p[z, x]
    assert abs(rank + entropy(sprob) - entropy(classes) - Ic(B1, E1)) < 1.0e-8
    loss = (
        rank * h(eta / 2)
        + h(dist / eta)
        + (n - rank) * dist / eta
        + h(dist)
        + 2 * n * dist
    )
    assert Ic(B, E) <= Ic(B1, E1) + loss + 1.0e-10
    return True


if __name__ == "__main__":
    rng = np.random.default_rng(23576)
    count = 0
    for n in [1, 2, 3]:
        for k in [1, 2, 3]:
            for trial in range(10):
                m = int(rng.integers(2, (1 << n) + 1))
                run(n, m, k, 1 + (1 << n) // m, rng)
                count += 1
    print(
        "Passed",
        count,
        "random encoder/decoder and partial-projection tests, including complex Kraus operators and correlated Pauli laws.",
    )

    rng = np.random.default_rng(782)
    count = sum(
        check(n, rng, kind) for kind in range(4) for n in range(1, 4) for _ in range(6)
    )
    assert count == 72
    print("Passed", count, "environment support and coherent-information comparisons.")
    assert (1 + sqrt(0.4)) / 2 > 0.816
    assert h(0.184) + 0.184 * log2(3) < 1
    # A fresh, independent shift produces a different phase bias.
    # For uniform shifts with matching phase, two copies at the same shift coincide.
    shared = sum(0.5 * (-1) ** (z ^ z) for z in range(2))
    separate = sum(0.25 * (-1) ** (z ^ w) for z in range(2) for w in range(2))
    assert shared == 1 and separate == 0
    print("Boundary constants and conditional-sampling negative control passed.")
