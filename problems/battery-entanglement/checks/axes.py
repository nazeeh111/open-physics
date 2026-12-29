"""Dense checks of the locality and Pauli bounds. Run with python3.13 -OB axes.py, NumPy >=2."""

from functools import reduce
from itertools import combinations

import numpy as np


def close(a, b, name):
    if not np.allclose(a, b, atol=2e-11, rtol=2e-11):
        raise AssertionError((name, np.max(np.abs(a - b))))


def bound(a, b, name):
    if not np.all(a <= b + 2e-11):
        raise AssertionError((name, np.max(a - b)))


def tensor(*parts):
    return reduce(np.kron, parts)


def site(i, p):
    return tensor(*[p if j == i else I for j in range(3)])


def half_comm(a, b):
    return 0.5j * (a @ b - b @ a)


def random_unitary(rng):
    return np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))[0]


I = np.eye(2)
X, Y, Z = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])
axes = (X, Y, Z)
local = np.array([[site(i, p) for p in axes] for i in range(3)])
words = ("XII", "IYI", "IIZ", "XXI", "IXZ", "YIY", "ZZX")
labels = np.array([list(word) for word in words])
support = labels != "I"
overlap = support @ support.T
k = support.sum(axis=1).max()
coeff = np.array([2, -4, 5, 7, -3, 6, -5])
w = abs(coeff) / (abs(coeff) @ support).max()
pauli = dict(zip("IXYZ", (I, *axes)))
strings = np.array(
    [np.sign(c) * tensor(*(pauli[p] for p in word)) for c, word in zip(coeff, words)]
)
products = strings[:, None] @ strings[None, :]
anti = np.linalg.norm(products - products.swapaxes(0, 1), axis=(-2, -1)) > 1
weights = np.outer(w, w)


def charger(rng, swaps):
    # Battery first, local auxiliary qubits next, and a common flag qubit last.
    # Build SWAPs by permuting basis states independently of Pauli extraction.
    lengths = np.array([2, -3, 4]) / np.sqrt(29)
    if swaps:
        v = 0
        basis = np.arange(64).reshape((2,) * 6)
        for i, flag in enumerate(axes):
            perm = basis.swapaxes(i, i + 3).ravel()
            u = np.kron(site(i, random_unitary(rng)), np.eye(8))
            v += lengths[i] * np.kron(u[:, perm] @ u.conj().T, flag)
        return v

    # D=0, with different tilted directions in two auxiliary sectors.
    v = 0
    for column in random_unitary(rng).T:
        sector = np.outer(column, column.conj())
        for i, flag in enumerate(axes):
            u = random_unitary(rng)
            v += lengths[i] * tensor(site(i, u @ Z @ u.conj().T), sector, flag)
    return v


def locality(parts, p, x):
    # In these examples each site's squared length is scalar after splitting
    # into axes for SWAPs or retaining the whole tilted direction for D=0.
    eye = np.eye(len(x))
    squares = []
    for block in parts:
        length2 = np.trace(block @ block, axis1=1, axis2=2).real / len(x)
        scale = length2.sum()
        restricted = np.einsum("ai,ijk->ajk", support, block) / np.sqrt(scale)
        s = support @ length2 / scale
        close(restricted @ restricted, s[:, None, None] * eye, "restricted square")
        terms = half_comm(p, block.sum(axis=0)) / np.sqrt(scale)
        bound(np.max(abs(np.linalg.eigvalsh(terms)), axis=1) ** 2, s, "term norm")
        for a, b in zip(*np.where(np.triu(~overlap))):
            close(terms[a] @ terms[b] + terms[b] @ terms[a], 0, "disjoint terms")
        y = np.einsum("a,aij->ij", w, terms)
        budget = np.sum(weights * overlap * np.sqrt(np.outer(s, s)))
        bound(max(abs(np.linalg.eigvalsh(y))) ** 2, budget, "overlap bound")
        bound(budget, k * (w @ s), "arithmetic mean and loads")
        bound(w @ s, 1, "site budget")
        squares.append(y @ y)
    bound(np.linalg.eigvalsh(x @ x - sum(squares))[-1], 0, "row contraction")


def pauli_bounds(v, sites, p, x, psi, sample):
    eye = np.eye(len(v) // 8)
    single = half_comm(np.kron(local, eye), sites[:, None]) @ psi
    scores = np.linalg.norm(single, axis=-1) ** 2
    r = scores.max(axis=1)
    best = tensor(*[axes[j] for j in scores.argmax(axis=1)], eye)
    u = (sites - best @ sites @ best) / 2
    for i, j in combinations(range(3), 2):
        close(u[i] @ u[j] + u[j] @ u[i], 0, "maximizing components")
    close(
        r.sum(), np.linalg.norm((v - best @ v @ best) @ psi / 2) ** 2, "joint maximum"
    )
    bound(r.sum(), 1, "site maxima")
    s = support @ r
    pieces = half_comm(p[:, None], sites[None, :]) @ psi
    vectors = half_comm(p, v) @ psi
    close(pieces.sum(axis=1), vectors, "local expansion")
    close(w @ vectors, x @ psi, "full commutator")
    for a, mask in enumerate(support):
        for subset in support:  # all nonempty subsets of three sites
            if np.all(~subset | mask):
                value = np.linalg.norm(pieces[a, subset].sum(axis=0)) ** 2
                close(value, np.linalg.norm(pieces[a, subset]) ** 2, "subset square")
                bound(value, subset @ r, "subset bound")

    gram = (vectors.conj() @ vectors.T).real
    close(np.sum(weights * gram), np.linalg.norm(x @ psi) ** 2, "ordered pairs")
    root = np.sqrt(s)
    cross = np.outer(root, root)
    bound(abs(gram[anti]), cross[anti], "anticommuting terms")
    mass = np.array([(w * root) @ (labels == p0) for p0 in "XYZ"])
    distinct = mass.sum(axis=0) ** 2 - (mass**2).sum(axis=0)
    bound(np.sum((weights * cross)[anti]), distinct.sum(), "different labels")
    bound(distinct, (2 / 3) * mass.sum(axis=0) ** 2, "three labels")
    bound(mass.sum(axis=0) ** 2, (w * s) @ support, "weighted site load")
    bound(distinct.sum(), 2 * k / 3, "anticommuting budget")

    exclusive = np.einsum("bid,ai->bad", pieces, ~support)
    inner = np.sum(exclusive.conj() * exclusive.swapaxes(0, 1), axis=-1)
    close(inner.real[~anti], 0, "commuting exclusive parts")
    shared = (support * r) @ support.T
    limit = np.sqrt(shared) * (root[:, None] + root[None, :])
    bound(abs(gram[~anti]), limit[~anti], "commuting terms")
    common = np.sum(weights * shared)
    side = np.sum(weights * overlap * s[:, None])
    close(common, r @ (w @ support) ** 2, "shared load identity")
    bound(common, 1, "shared budget")
    bound(side, k, "overlap budget")
    bound(np.sum((weights * limit)[~anti]), 2 * np.sqrt(common * side), "Cauchy")
    if sample:
        # XXI and IXZ commute but their exclusive parts need not be orthogonal
        # over the complex numbers. Dropping the shared part would also fail.
        bound(1e-7, abs(inner[3, 4].imag), "nonzero imaginary overlap")
        bound(1e-7, abs(gram[3, 4]), "shared contribution")
        bound(1e-7, max(abs(gram[anti])), "anticommuting contribution")


def split(d, q, sites):
    """Recover auxiliary corrections by projecting onto odd words.

    In these realizations the site odd space closes at length three. Verify
    closure by right multiplication by every pair, then test all squares.
    """
    corrections = []
    for group in q:
        q2 = (group[:, None] @ group).reshape(-1, *d.shape)
        q3 = (group[:, None] @ q2).reshape(-1, *d.shape)
        words = np.concatenate([group, q3]).reshape(-1, d.size).T
        u, sigma, _ = np.linalg.svd(words, full_matrices=False)
        basis = u[:, sigma > 1e-11]
        next_words = (words.T.reshape(-1, 1, *d.shape) @ q2).reshape(-1, d.size).T
        close(basis @ (basis.conj().T @ next_words), next_words, "odd span closure")
        x = (basis @ (basis.conj().T @ d.ravel())).reshape(d.shape)
        close(x, x.conj().T, "Hermitian projection")
        close((d - x) @ group + group @ (d - x), 0, "single site equations")
        corrections.append(x)
    rest = d - sum(corrections)
    parts = sites.sum(axis=1) + np.kron(np.eye(8), corrections)
    total = np.kron(np.eye(8), rest @ rest)
    for i, a in enumerate(parts):
        s = corrections[i] @ corrections[i] + (q[i] @ q[i]).sum(axis=0)
        close(a @ a, np.kron(np.eye(8), s), "distributed square")
        total += a @ a
        for b in parts[:i]:
            close(a @ b + b @ a, 0, "distinct odd words")
        aux = np.kron(np.eye(8), rest)
        close(a @ aux + aux @ a, 0, "residual correction")
    close(total, np.eye(len(total)), "square budget")
    return parts


def trial(rng, swaps):
    v = charger(rng, swaps)
    eye = np.eye(len(v) // 8)
    close(v, v.conj().T, "Hermitian charger")
    close(v @ v, np.eye(len(v)), "involution")
    blocks = v.reshape(8, len(eye), 8, len(eye))
    d = np.trace(blocks, axis1=0, axis2=2) / 8
    q = np.einsum("ipjk,kajb->ipab", local, blocks) / 8
    sites = np.einsum("ipjk,ipab->ipjakb", local, q).reshape(3, 3, *v.shape)
    close(np.kron(np.eye(8), d) + sites.sum(axis=(0, 1)), v, "Pauli expansion")
    close(d @ d + (q @ q).sum(axis=(0, 1)), eye, "coefficient squares")
    noncommuting = np.linalg.norm(half_comm(q[:, 0], q[:, 1]), axis=(-2, -1))
    if swaps:
        bound(1e-3, np.linalg.norm(d), "auxiliary-only term")
        bound(1e-3, noncommuting, "noncommuting local coefficients")
    else:
        close(d, 0, "no auxiliary-only term")
        close(noncommuting, 0, "commuting local coefficients")
    p = np.kron(strings, eye)
    h = np.einsum("a,aij->ij", w, strings)
    x = half_comm(np.kron(h, eye), v)
    directions = sites.swapaxes(0, 1) if swaps else sites.sum(axis=1)[None]
    locality(directions, p, x)
    locality([split(d, q, sites)], p, x)
    eig, basis = np.linalg.eigh(x)
    peak = np.argmax(abs(eig))
    bound(eig[peak] ** 2, k, "general locality")
    bound(eig[peak] ** 2, 2 * k / 3 + 2 * np.sqrt(k), "Pauli bound")
    psi = rng.normal(size=len(v)) + 1j * rng.normal(size=len(v))
    pauli_bounds(v, sites.sum(axis=1), p, x, psi / np.linalg.norm(psi), True)
    pauli_bounds(v, sites.sum(axis=1), p, x, basis[:, peak], False)


if __name__ == "__main__":
    rng = np.random.default_rng(20261228)
    for swaps in (True, False):
        trial(rng, swaps)
    print(
        "OK. Locality and Pauli bounds for three rotated SWAPs and two tilted sectors."
    )
