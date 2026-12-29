"""Stress the odd-word projection with nonzero residual and varying squares.

Run python3 -OB sectors.py with NumPy 2.
"""

from functools import reduce
from itertools import combinations

import numpy as np

I = np.eye(2)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])
frame = X, Y, Z


def require(value, label):
    if not value:
        raise ArithmeticError(label)


def close(x, y, label):
    require(np.max(abs(x - y)) < 3e-11, label)


def tensor(*items):
    return reduce(np.kron, items)


def local(site, a):
    return tensor(*(a if site == j else I for j in range(3)))


def rotate(rng, k):
    return np.linalg.qr(rng.normal(size=(k, k)) + 1j * rng.normal(size=(k, k)))[0]


def odd_projection(d, group):
    # Close the odd space under multiplication by all pairs. Use a full
    # numerical rank check after each step, without a preset word cutoff.
    def span(items):
        z = np.array(items).reshape(-1, d.size).T
        u, s, _ = np.linalg.svd(z, full_matrices=False)
        return u[:, s > 1e-10]

    basis = span(group)
    while True:
        items = [u.reshape(d.shape) for u in basis.T]
        enlarged = span(
            items + [q @ a @ b for q in items for a in group for b in group]
        )
        if enlarged.shape == basis.shape:
            break
        basis = enlarged
    return (basis @ (basis.conj().T @ d.ravel())).reshape(d.shape)


def charger(rng):
    # Two sectors with different weights, a SWAP on site 0 and one
    # direction on site 1. Auxiliary factors are sector, SWAP partner, flag.
    uu = rotate(rng, 8)
    projectors = np.array(
        [uu[:, :4] @ uu[:, :4].conj().T, uu[:, 4:] @ uu[:, 4:].conj().T]
    )

    def aux(weights, partner, flag):
        a = tensor(np.diag(weights) / 13.0, partner, flag)
        return uu @ a @ uu.conj().T

    d1 = aux([3, 5], I, X) / 2
    residual = aux([12, 0], I, Z)
    spin = (X + 2 * Y + 3 * Z) / np.sqrt(14)
    v = np.kron(np.eye(8), d1 + residual)
    v += sum(np.kron(local(0, a), aux([3, 5], a, X)) for a in frame) / 2
    v += np.kron(local(1, spin), aux([4, 12], I, Y))
    close(v @ v, np.eye(64), "charger square")
    reshaped = v.reshape(8, 8, 8, 8)
    extract = lambda p: np.einsum("ij,jaib->ab", p, reshaped) / 8
    d = extract(np.eye(8))
    pieces = []
    for site in (0, 1):
        group = [extract(local(site, a)) for a in frame]
        correction = odd_projection(d, group)
        close(correction, d1 if site == 0 else 0, "projected correction")
        for q in group:
            close(
                (d - correction) @ q + q @ (d - correction), 0, "one-site coefficient"
            )
        pieces.append(
            np.kron(np.eye(8), correction)
            + sum(np.kron(local(site, a), q) for a, q in zip(frame, group))
        )
    rest = v - sum(pieces)
    close(rest, np.kron(np.eye(8), residual), "positive residual norm")
    require(np.linalg.norm(rest) > 1, "residual exercised")
    for a, b in combinations([rest, *pieces], 2):
        close(a @ b + b @ a, 0, "distributed anticommutation")
    weights = np.array([[3, 4, 0], [5, 12, 0]]) ** 2 / 169
    orthogonal = np.array([np.kron(np.eye(8), p) for p in projectors])
    for j, a in enumerate(pieces):
        close(a @ a, np.einsum("s,sij->ij", weights[:, j], orthogonal), "sector square")
    return v, orthogonal, weights


def general(rng, support):
    # A random Hermitian matrix in the algebra on the given sites.
    h = np.eye(8, dtype=complex)
    for _ in range(5):
        factors = []
        for present in support:
            u = rotate(rng, 2)
            factors.append(u @ Z @ u.conj().T if present else I)
        h += rng.normal() * tensor(*factors)
    return h / max(abs(np.linalg.eigvalsh(h)))


def trial():
    rng = np.random.default_rng(661)
    v, sectors, weights = charger(rng)
    labels = ("XII", "IYI", "XYZ", "YIZ", "IXX", "ZZI")
    supports = np.array([[c != "I" for c in word] for word in labels])
    coeff = np.arange(1, len(labels) + 1, dtype=float)
    coeff /= max(coeff @ supports)
    k = supports.sum(axis=1).max()
    letters = dict(zip("IXYZ", (I, X, Y, Z)))
    for pauli in (False, True):
        terms = (
            [tensor(*(letters[c] for c in word)) for word in labels]
            if pauli
            else [general(rng, support) for support in supports]
        )
        operators = np.array([np.kron(p, np.eye(8)) for p in terms])
        half = 0.5j * (operators @ v - v @ operators)
        for i, j in combinations(range(len(labels)), 2):
            if not (supports[i] & supports[j]).any():
                close(half[i] @ half[j] + half[j] @ half[i], 0, "exclusive sites")
        for sector, lengths in zip(sectors, weights):
            close(sector @ half, half @ sector, "simultaneous block")
            s = supports @ lengths
            eigenvalues = np.linalg.eigvalsh(sector @ half)
            require(
                np.all(np.max(abs(eigenvalues), axis=1) ** 2 <= s + 1e-10), "term norm"
            )
            total = np.einsum("a,aij->ij", coeff, sector @ half)
            overlap = supports @ supports.T
            budget = np.sum(np.outer(coeff * np.sqrt(s), coeff * np.sqrt(s)) * overlap)
            norm2 = max(abs(np.linalg.eigvalsh(total))) ** 2
            require(norm2 < budget + 1e-10 and budget <= k + 1e-10, "full bound")
    print("OK. Nonzero residual, nonscalar squares, Pauli and general Hermitian terms.")


if __name__ == "__main__":
    trial()
