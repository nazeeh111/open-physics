"""Check the commuting-or-anticommuting bound in 'Sharper locality constants'.

Run with Python 3.13 and NumPy 2 or later. We test the corrected *operator*
inequality on every pair, so no choice of input state is needed here.
These numerical examples check the conventions used in the proof.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations_with_replacement, product

import numpy as np

TOL = 1e-10
RNG = np.random.default_rng(831574)
ID = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1, -1]).astype(complex)
PAULI = (ID, X, Y, Z)


def tensor(*factors):
    result = factors[0]
    for factor in factors[1:]:
        result = np.kron(result, factor)
    return result


def rotation():
    matrix = RNG.normal(size=(2, 2)) + 1j * RNG.normal(size=(2, 2))
    return np.linalg.qr(matrix)[0]


def direction():
    unitary = rotation()
    return unitary @ Z @ unitary.conj().T


def require(condition, message):
    if not condition:
        raise ValueError(message)


def largest(matrix):
    require(np.linalg.norm(matrix - matrix.conj().T) < TOL, "Expected Hermitian matrix")
    return np.linalg.eigvalsh(matrix)[-1]


def symmetric(a, b):
    """The expectation is the real dot product of two Hermitian actions."""
    pair = a @ b
    return (pair + pair.conj().T) / 2


def local_density(term, site):
    """Recover R_ia directly from a three-qubit interaction, or None off support."""
    left, right = 2**site, 2 ** (2 - site)
    blocks = term.reshape(left, 2, right, left, 2, right)
    # Trace out the site against each Pauli. The real Gram matrix of the
    # last three coefficients has range equal to the local vector span.
    columns = np.stack(
        [np.einsum("ji,aibcjd->abcd", p, blocks).ravel() / 2 for p in PAULI]
    )
    if np.linalg.norm(columns[1:]) < TOL:
        return None
    if np.linalg.norm(columns[0]) > TOL:
        return np.eye(3) / 3
    gram = (columns[1:] @ columns[1:].conj().T).real
    values, vectors = np.linalg.eigh(gram)
    basis = vectors[:, values > TOL]
    require(basis.shape[1] > 0, "Cannot identify the local Pauli span")
    return basis @ basis.T / basis.shape[1]


@dataclass
class Term:
    """One interaction H_a, its matrices R_ia, K_{a,i}, K_a and the scalar s_a."""

    battery: np.ndarray
    density: dict
    pieces: dict
    total: np.ndarray
    weight: float


def expand(battery, drive, p2):
    require(np.linalg.norm(battery - battery.conj().T) < TOL, "Non-Hermitian term")
    require(abs(np.linalg.norm(battery, 2) - 1) < TOL, "Unnormalized term")
    density = {}
    for i in range(3):
        rho = local_density(battery, i)
        if rho is not None:
            density[i] = rho
    joint = np.kron(battery, np.eye(len(drive[0]) // 8))
    pieces = {i: 0.5j * (joint @ drive[i] - drive[i] @ joint) for i in density}
    total = sum(pieces.values())
    direct = 0.5j * (joint @ sum(drive) - sum(drive) @ joint)
    require(np.linalg.norm(total - direct) < TOL, "Incorrect battery support")
    return Term(battery, density, pieces, total, sum(p2[i] for i in density))


def check_pair(a, b, p2, counts):
    common = a.pieces.keys() & b.pieces.keys()
    h = (a.weight + b.weight) / 2
    z = sum(p2[i] for i in common)
    correlation = symmetric(a.total, b.total)
    gram = np.zeros_like(correlation)
    beta = []
    for i in common:
        coefficient = 3 * np.trace(a.density[i] @ b.density[i]) - 1
        beta.append(coefficient)
        gram += coefficient * symmetric(a.total - a.pieces[i], b.total - b.pieces[i])

    ab = a.battery @ b.battery
    m = len(common)
    if np.linalg.norm(ab - ab.conj().T) < TOL:
        bound = np.sqrt(z * (2 * h - z))
        require(np.linalg.norm(correlation, 2) <= bound + TOL, "Double commutator")
        if not common:
            kind = "disjoint"
        elif min(beta) > 2 - TOL:
            kind = "matching"
            residual = gram - 2 * (m - 1) * correlation
            require(np.linalg.norm(residual) < TOL, "Matching-site identity")
        else:
            kind = "zero product" if np.linalg.norm(ab) < TOL else "other commuting"
            require(sum(map(abs, beta)) <= 2 * (m - 1) + TOL, "Commuting directions")
        allowance = 5 * z / 12
    else:
        require(np.linalg.norm(ab + ab.conj().T) < TOL, "Invalid sign relation")
        require(sum(beta) <= 2 * m - 3 + TOL, "Anticommuting directions")
        kind = "anticommuting"
        allowance = z / 3
    excess = largest(correlation + gram / 3) - 2 * m * h / 3
    require(excess <= allowance + TOL, f"{kind} pair excess {excess} > {allowance}")
    counts[kind] += 1
    return excess


def equality_example():
    """One commuting pair attains the coefficient 5/12 in the pair estimate."""
    p2 = np.array([8, 5, 5]) / 18
    axes = [tensor(X, ID, ID, X), tensor(ID, Z, ID, Y), tensor(ID, ID, Z, Z)]
    drive = [np.sqrt(w) * axis for w, axis in zip(p2, axes, strict=True)]
    a = expand(tensor(Z, X, ID), drive, p2)
    b = expand(tensor(Z, ID, X), drive, p2)
    ratio = check_pair(a, b, p2, Counter()) / p2[0]
    require(abs(ratio - 5 / 12) < TOL, "Commuting equality example")
    print(f"Commuting pair excess per unit of shared squared weight = {ratio:.12g}")


def main():
    equality_example()
    # Each battery site couples to a different Pauli on the last qubit.
    # A reflection on site 0 and a private auxiliary also has an
    # auxiliary-only part and noncommuting coefficients at this site.
    p2 = np.array([0.33, 0.55, 0.12])
    swap = sum(tensor(p, ID, ID, p) for p in PAULI) / 2
    axes = [
        tensor(swap, X),
        tensor(ID, direction(), ID, ID, Y),
        tensor(ID, ID, direction(), ID, Z),
    ]
    drive = [np.sqrt(w) * axis for w, axis in zip(p2, axes, strict=True)]
    require(np.linalg.norm(sum(drive) @ sum(drive) - np.eye(32)) < TOL, "Drive square")

    # Entangling conjugation preserves the sign of every commutation
    # relation and gives a range of local coefficient spaces.
    angle = 0.41
    entangler = np.cos(angle) * np.eye(8) + 1j * np.sin(angle) * tensor(Z, X, ID)
    unitary = tensor(rotation(), rotation(), rotation()) @ entangler
    family = [
        expand(unitary @ tensor(*word) @ unitary.conj().T, drive, p2)
        for word in list(product(PAULI, repeat=3))[1:]
    ]
    counts = Counter()
    for a, b in combinations_with_replacement(family, 2):
        check_pair(a, b, p2, counts)

    # On one shared site the transverse term has two Pauli directions
    # perpendicular to the other's line. They match on the third site.
    transverse = (tensor(X, X, Y) + tensor(Y, Z, Y)) / 2
    check_pair(
        expand(transverse, drive, p2), expand(tensor(Z, ID, Y), drive, p2), p2, counts
    )
    p0, p1 = (ID + Z) / 2, (ID - Z) / 2
    for _ in range(12):
        # Orthogonal projections permit nonparallel factors on other sites.
        a = tensor(p0, X, Y)
        b = tensor(p1, direction(), direction())
        check_pair(expand(a, drive, p2), expand(b, drive, p2), p2, counts)
        a = tensor(p0, X, ID) + tensor(p1, direction(), ID)
        b = tensor(p0, ID, Y) + tensor(p1, ID, direction())
        check_pair(expand(a, drive, p2), expand(b, drive, p2), p2, counts)
    require(len(counts) == 5, "A pair class was not tested")

    # Normalize a full battery by its actual maximum site load.
    weights = RNG.uniform(0.1, 1, len(family))
    load = max(
        sum(w for w, a in zip(weights, family, strict=True) if i in a.pieces)
        for i in range(3)
    )
    battery = sum(w * a.battery for w, a in zip(weights, family, strict=True)) / load
    joint = np.kron(battery, np.eye(4))
    V = sum(drive)
    power = np.linalg.norm(0.5j * (joint @ V - V @ joint), 2) ** 2
    k = max(len(a.pieces) for a in family)
    require(power <= 2 * k / 3 + 5 / 12 + TOL, "Full battery bound")
    print("Unordered pairs including diagonals", dict(sorted(counts.items())))
    print(f"Full normalized commutator squared = {power:.8g}")


if __name__ == "__main__":
    main()
