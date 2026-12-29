"""Independent finite checks. Run with Python 3 and NumPy, no other local modules."""

from collections import Counter
from itertools import combinations
from math import sqrt

import numpy as np


def close(actual, expected, tol=2e-11):
    error = np.max(np.abs(np.asarray(actual) - np.asarray(expected)))
    if not (error <= tol):
        raise ValueError(f"{error=}, {tol=}")


def check_improvement():
    # Pauli column order is scalar, X, Y, Z. J=all ones, O=ones on distinct
    # traceless axes only. Clear denominators to check the PSD identities exactly.
    J = np.ones((4, 4), dtype=int)
    I = np.eye(4, dtype=int)
    O = np.zeros_like(I)
    O[1:, 1:] = 1 - np.eye(3, dtype=int)
    U4, Q4 = J + 4 * I, J - 4 * O
    e = np.array([1, 0, 0, 0])
    y = np.array([0, 1, 1, 1])
    w = 3 * e + y
    E = np.outer(e, e)
    Y = np.outer(y, y)
    close(U4 - Q4, 4 * (E + Y), 0)
    close(6 * (U4 + Q4), 4 * np.outer(w, w) + 16 * (3 * (I - E) - Y), 0)

    # Two shared sites, private battery site per interaction, one auxiliary.
    # Generate both shared drives in turn, including auxiliary-only pieces.
    rng = np.random.default_rng(128391)
    pauli = [
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -1j], [1j, 0]]),
        np.diag([1, -1]),
    ]

    def reflection(n):
        d = 2**n
        q = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))[0]
        return (
            q * rng.permutation([1] + [-1] + list(rng.choice([1, -1], d - 2)))
        ) @ q.conj().T

    def embed(H, sites):
        # Independent computational basis action (least significant bit 0).
        out = np.zeros((32, 32), complex)
        for other in range(32):
            if any(other & (1 << s) for s in sites):
                continue
            inds = [
                other + sum(((t >> j) & 1) << site for j, site in enumerate(sites))
                for t in range(1 << len(sites))
            ]
            out[np.ix_(inds, inds)] = H
        return out

    axes = [[embed(sigma, [i]) for sigma in pauli] for i in (0, 1)]

    def columns(K, site):
        conj = [P @ K @ P for P in axes[site]]
        f = (K + sum(conj)) / 4
        return [f] + [(K + c) / 2 - f for c in conj]

    def sym(A, B):
        return (A @ B + B @ A) / 2

    def bound(H, c):
        eig = np.linalg.eigvalsh(H)
        if not (np.max(np.abs(eig)) <= c + 2e-11):
            raise ValueError((eig[0], eig[-1], c))

    for trial in range(80):
        j = trial % 2
        w = embed(reflection(2), [j, 4])
        A, B = [embed(reflection(3), [0, 1, p]) for p in (2, 3)]
        if trial % 5 == 0:
            B = A
        K, L = [0.5j * (T @ w - w @ T) for T in (A, B)]
        c = sym(K, L)
        a, b = columns(K, j), columns(L, j)
        close(a[0], 0)
        close(b[0], 0)
        d = sum(sym(u, v) for u, v in zip(a, b))
        a, b = columns(K, 1 - j), columns(L, 1 - j)
        mismatch = sum(sym(a[i], b[h]) for i in (1, 2, 3) for h in (1, 2, 3) if i != h)
        bound(d - c / 4, 3 / 4)
        bound(c / 4 - mismatch, 5 / 4)
        bound(d - mismatch, 2)
    print(
        "Two-site refinement: exact integer PSD identities and 80 operator tests passed."
    )


def bose(n):
    order = 2 * n + 1
    inv = n + 1
    triples = [(3 * x, 3 * x + 1, 3 * x + 2) for x in range(order)]
    for x, y in combinations(range(order), 2):
        z = ((x + y) * inv) % order
        for b in range(3):
            triples.append((3 * x + b, 3 * y + b, 3 * z + (b + 1) % 3))
    return triples


def geometry(n):
    m = 6 * n + 3
    triples = bose(n)
    words = {(label, t): {label: "X"} for label in range(m) for t in range(3)}
    pair_count = Counter()
    for grid, labels in enumerate(triples):
        pair_count.update(tuple(sorted(pair)) for pair in combinations(labels, 2))
        for r in range(3):
            for c in range(3):
                bit = m + 9 * grid + 3 * r + c
                for label, t, axis in zip(labels, (r, c, (c - r) % 3), "XZY"):
                    words[label, t][bit] = axis
    close(len(pair_count), m * (m - 1) // 2, 0)
    if set(pair_count.values()) != {1}:
        raise ValueError("Repeated pair")
    k = 1 + 3 * (m - 1) // 2
    close([len(w) for w in words.values()], k, 0)
    load = Counter(i for w in words.values() for i in w)
    close(len(load), m + 9 * len(triples), 0)
    close(list(load.values()), 3, 0)
    for a, b in combinations(words, 2):
        (i,) = words[a].keys() & words[b].keys()
        if (words[a][i] == words[b][i]) != (a[0] == b[0]):
            raise ValueError((a, b, i))
    close(4 * m, (8 * k + 4) / 3, 0)
    return words


def physical_three():
    words = geometry(0)
    dim = 2**13
    idx = np.arange(dim)

    def pauli(word):
        flips = sum(1 << i for i, v in word.items() if v in "XY")
        phase = 1j ** sum(v == "Y" for v in word.values()) * np.ones(dim)
        for site, v in word.items():
            if v in "YZ":
                phase *= 1 - 2 * ((idx >> site) & 1)
        new = idx ^ flips
        return lambda state: (phase * state)[new]

    T = {key: pauli(word) for key, word in words.items()}
    D = [pauli({i: "Z", 12: v}) for i, v in enumerate("XYZ")]

    def R(i, x):
        return sum(T[i, t](x) for t in range(3)) / 3

    def H(x):
        return sum(R(i, x) for i in range(3))

    def C(x):
        return sum(p(x) for p in D)

    def S(i, x):
        return 1j * R(i, D[i](x))

    def comm(x):
        return 1j * (C(H(x)) - H(C(x)))

    rng = np.random.default_rng(74083)
    x = rng.normal(size=dim) + 1j * rng.normal(size=dim)
    for i in range(3):
        for t in (1, 2):
            x = (x + T[i, 0](T[i, t](x))) / 2
    for i in range(3):
        for t in (1, 2):
            close(T[i, 0](x), T[i, t](x))
    close(H(H(x)), 3 * x)
    close(C(C(x)), 3 * x)
    x = x - H(x) / sqrt(3)
    for i in (1, 2):
        x = (x + S(0, S(i, x))) / 2
    x = x / np.linalg.norm(x)
    y = C(x) / sqrt(3)
    close(H(x), -sqrt(3) * x)
    close(H(y), sqrt(3) * y)
    close(comm(comm(x)), 36 * x)
    close(np.linalg.svd(x.reshape(2, -1), compute_uv=False) ** 2, [0.5, 0.5])
    peak = (x - 1j * y) / sqrt(2)
    close(comm(peak), 6 * peak)
    print(
        "m=3 physical model: k=4, g=1, 8192 amplitudes, two Schmidt weights 1/2, P=6, ||[H,C]||=6."
    )


if __name__ == "__main__":
    check_improvement()
    for n in range(8):
        geometry(n)
    print("Bose triples: label counts 3,9,15,21,27,33,39,45 passed.")
    physical_three()
