"""Exercise the two arbitrary-interaction proofs in 'Sharper locality constants'.

Run with Python 3.13 and NumPy 2 or later. The Pauli components acting on
the input and the projection factors depend on the state. We test extremal
eigenvectors of the physical commutator and independent random states.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product

import numpy as np

TOL = 1e-10
RNG = np.random.default_rng(62917)
ID = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1, -1]).astype(complex)


def tensor(*factors):
    result = factors[0]
    for factor in factors[1:]:
        result = np.kron(result, factor)
    return result


def place(matrix, sites, qubits):
    """Insert an operator on specified sites, indexing from the left."""
    order = list(sites) + [i for i in range(qubits) if i not in sites]
    axes = [order.index(i) for i in range(qubits)]
    full = np.kron(matrix, np.eye(2**qubits // len(matrix)))
    blocks = full.reshape([2] * (2 * qubits))
    return blocks.transpose(axes + [i + qubits for i in axes]).reshape(full.shape)


def check(value, bound, label):
    if not np.isfinite(value) or not np.isfinite(bound) or value > bound + TOL:
        raise ValueError(f"{label} gave {value}, upper bound {bound}")


def dot(a, b):
    return np.vdot(a, b).real


def reflection(size):
    matrix = RNG.normal(size=(size, size)) + 1j * RNG.normal(size=(size, size))
    vectors = np.linalg.qr(matrix)[0][:, : RNG.integers(1, size)]
    return np.eye(size) - 2 * vectors @ vectors.conj().T


@dataclass
class Term:
    """K_{a,i}, K_a and the squared drive weight s_a on the supplied support."""

    pieces: dict
    total: np.ndarray
    weight: float


def expand(battery, sites, drive, p2):
    check(np.linalg.norm(battery - battery.conj().T), 0, "Hermiticity")
    check(abs(np.linalg.norm(battery, 2) - 1), 0, "Interaction normalization")
    joint = np.kron(battery, np.eye(len(drive[0]) // len(battery)))
    parts = {i: 0.5j * (joint @ drive[i] - drive[i] @ joint) for i in sites}
    total = sum(parts.values())
    direct = 0.5j * (joint @ sum(drive) - sum(drive) @ joint)
    check(np.linalg.norm(total - direct), 0, "Support reduction")
    return Term(parts, total, sum(p2[i] for i in sites))


def columns(matrix, psi, site):
    """Extract the four Pauli components by averaging local conjugations."""
    n = len(psi).bit_length() - 1
    x = matrix @ psi
    rotated = []
    for p in (X, Y, Z):
        op = place(p, (site,), n)
        rotated.append(op @ (matrix @ (op @ psi)))
    scalar = (x + sum(rotated)) / 4
    triple = (x + np.array(rotated)) / 2 - scalar
    return scalar, triple


@dataclass
class Site:
    """The factor r_a and Pauli triples for K_{a,i}, K_a and K_a - K_{a,i}/2."""

    projection: float
    charged: np.ndarray
    general: np.ndarray
    simple: np.ndarray


def gram(a, b):
    return 3 * dot(a, b) - dot(a.sum(axis=0), b.sum(axis=0))


def site_vectors(term, psi, p2):
    x = term.total @ psi
    result = {}
    for i, piece in term.pieces.items():
        f, general = columns(term.total, psi, i)
        scalar, charged = columns(piece, psi, i)
        check(np.linalg.norm(scalar), 0, "Charged identity component")
        check(dot(charged, charged), p2[i], "Charged column")
        projected = x if dot(f, f) < 1e-26 else x - dot(f, x) / dot(f, f) * f
        r = dot(projected, projected) / term.weight
        simple = general - charged / 2
        check(r * gram(general, general), 2 * term.weight, "General diagonal")
        check(r * gram(simple, simple), 2 * term.weight - p2[i], "Simple diagonal")
        result[i] = Site(r, charged, general, simple)
    return result


def check_pair(a, b, left, right, psi, p2, counts):
    shared = a.pieces.keys() & b.pieces.keys()
    m = len(shared)
    counts[m] += 1
    z = sum(p2[i] for i in shared)
    h = (a.weight + b.weight) / 2
    scale = np.sqrt(a.weight * b.weight)
    x, y = a.total @ psi, b.total @ psi
    c = dot(x, y)
    general = simple = c
    mismatch = 0.0
    for i in shared:
        first, second = left[i], right[i]
        r = np.sqrt(first.projection * second.projection)
        g = r * gram(first.general, second.general)
        half = r * gram(first.simple, second.simple)
        general += 2 * g / 9
        simple += half / 3
        if m == 1:
            u, v = a.pieces[i] @ psi, b.pieces[i] @ psi
            d = dot(first.charged, second.charged)
            check(c, r * h, "Projected correlation")
            check(d, z + 2 * min(0, dot(u, v)) / 3, "Single-site column")
            predicted = r * (3 * d / 4 - dot(x - u / 2, y - v / 2))
            check(abs(half - predicted), 0, "Single-site identity")
        if m == 2:
            # Keep unnormalized vectors, multiplying the two-site estimates
            # in the paper by sqrt(s_a s_b).
            p, q = first.general, second.general
            beta = dot(p.sum(axis=0), q.sum(axis=0)) - dot(p, q)
            mismatch += beta
            if g >= scale / 2:
                counts["tradeoff"] += 1
                check(g + 1.5 * beta, 2 * scale, "Two-site tradeoff")
    if not shared:
        check(abs(c), 0, "Disjoint correlation")
    if m == 2:
        check(abs(c - mismatch), 2 * z, "Two-site mismatch")
        check(general, 14 * scale / 9 + 2 * z / 3, "Normalized two-site bound")
    check(general, 7 * m * h / 9 + 2 * z / 3, "Unrestricted pair")
    if m <= 1 or a is b:
        check(simple, 2 * (m * h + z) / 3, "Simple pair")
    return general, simple


def battery_test(simple, p2, counts):
    # Three battery qubits, a private auxiliary on the first site and
    # an auxiliary Pauli triple. The private reflection can have an
    # identity component on the battery.
    axes = [
        tensor(place(reflection(4), (0, 3), 4), X),
        tensor(ID, reflection(2), ID, ID, Y),
        tensor(ID, ID, reflection(2), ID, Z),
    ]
    drive = [np.sqrt(w) * axis for w, axis in zip(p2, axes, strict=True)]
    V = sum(drive)
    check(np.linalg.norm(V @ V - np.eye(len(V))), 0, "Charger square")
    k = 2 if simple else 3
    sites = [s for j in range(1, k + 1) for s in combinations(range(3), j)]
    interactions = [place(reflection(2 ** len(s)), s, 3) for s in sites]
    terms = [expand(H, s, drive, p2) for H, s in zip(interactions, sites, strict=True)]
    weights = RNG.uniform(0.1, 1, len(sites))
    weights /= max(
        sum(w for w, s in zip(weights, sites, strict=True) if i in s) for i in range(3)
    )
    H = sum(w * term for w, term in zip(weights, interactions, strict=True))
    joint = np.kron(H, np.eye(4))
    K = 0.5j * (joint @ V - V @ joint)
    values, states = np.linalg.eigh(K)
    bound = 2 * (k + 1) / 3 if simple else 7 * k / 9 + 2 / 3
    check(np.max(np.abs(values)) ** 2, bound, "Full battery spectrum")
    random = RNG.normal(size=len(V)) + 1j * RNG.normal(size=len(V))
    for psi in (states[:, 0], states[:, -1], random / np.linalg.norm(random)):
        data = [site_vectors(a, psi, p2) for a in terms]
        corrected = 0.0
        for i, j in product(range(len(terms)), repeat=2):
            pair = check_pair(terms[i], terms[j], data[i], data[j], psi, p2, counts)
            corrected += weights[i] * weights[j] * (pair[1] if simple else pair[0])
        check(dot(K @ psi, K @ psi), corrected, "Sum of Gram corrections")
        check(corrected, bound, "Weighted pair sum")


def overlap_example(m):
    """Exact boundary examples with m shared undriven sites and two private drives."""
    dim = 2**m
    flip = tensor(*([X] * m))
    if m == 1:
        other = Z
    elif m == 2:
        other = 1j * flip @ (tensor(Z, ID) + tensor(ID, Z)) / 2
    else:
        majority = np.diag([1 if j.bit_count() < 2 else -1 for j in range(8)])
        other = 1j * flip @ majority
    # Each term also has one private driven qubit in the +Y eigenstate.
    battery_a = tensor(flip, X, ID)
    battery_b = tensor(other, ID, X)
    p2 = [0.0] * m + [0.5, 0.5]
    drive = [np.zeros((8 * dim, 8 * dim))] * m + [
        tensor(np.eye(dim), Z, ID, X) / np.sqrt(2),
        tensor(np.eye(dim), ID, Z, Z) / np.sqrt(2),
    ]
    a = expand(battery_a, [*range(m), m], drive, p2)
    b = expand(battery_b, [*range(m), m + 1], drive, p2)
    plus = np.array([1, 1j]) / np.sqrt(2)
    if m == 1:
        # Shared qubit and the last auxiliary are in a Bell state.
        psi = sum(tensor(e, plus, plus, e) for e in np.eye(2)) / np.sqrt(2)
    else:
        psi = tensor(np.eye(dim)[0], plus, plus, plus)
    left, right = (site_vectors(t, psi, p2) for t in (a, b))
    general, simple = check_pair(a, b, left, right, psi, p2, Counter())
    # Both terms have s_a = 1/2. Doubling returns the unit-scale estimates.
    if m == 1:
        check(abs(2 * general - 7 / 9), 0, "Single-site general equality")
        check(abs(2 * simple - 2 / 3), 0, "Simple equality")
    elif m == 2:
        # The two corrections sit exactly at the threshold in the local tradeoff.
        for i in range(2):
            r = np.sqrt(left[i].projection * right[i].projection)
            g = r * gram(left[i].general, right[i].general)
            check(abs(2 * g - 0.5), 0, "Two-site threshold")
        check(abs(2 * general - 11 / 9), 0, "Two-site corrected pair")
    else:
        check(abs(2 * general - 7 / 3), 0, "Triple-overlap general equality")
        # Replacing 7/9 by 2/3 in this particular pair proof fails.
        check(abs(2 * simple - 3), 0, "Triple-overlap obstruction")


def main():
    for m in (1, 2, 3):
        overlap_example(m)
    counts = Counter()
    for weights in ([0.33, 0.55, 0.12], [1e-5, 0.24, 0.75999], [0.998, 0.001, 0.001]):
        for simple in (True, False):
            battery_test(simple, np.array(weights), counts)
    if not counts["tradeoff"]:
        raise ValueError("No instance exercised the two-site tradeoff")
    print(
        "Single-site equality, two-site threshold and triple-overlap obstruction verified"
    )
    print("Ordered pair counts by intersection size", [counts[m] for m in range(4)])
    print("Local two-site tradeoff checks", counts["tradeoff"])


if __name__ == "__main__":
    main()
