"""A six-qubit check of conditional rounding, including repeated terms.

The four quantum spins are grouped A:1, B:2, C:1 with two other spins
serving as classical controls u and z. All physical terms touch at most
three spins. Deliberately vary the incidence algebras with the local
classical tables to exercise the enlargement. They are supplied for this
example, not computed by solving the general optimization problem.
"""
from itertools import product
import numpy as np


def hermitian(d, rng):
    h = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    h += h.conj().T
    return h / np.linalg.norm(h, 2)


def rotation(d, angle, rng):
    values, vectors = np.linalg.eigh(hermitian(d, rng))
    return (vectors * np.exp(1j * angle * values)) @ vectors.conj().T


def conjugate(u, matrix):
    return u @ matrix @ u.conj().T


def norm(m):
    return np.linalg.norm(m, 2)


def max_commutator(items):
    return max(norm(a @ b - b @ a) for a, b in product(items, repeat=2))


def embed(op, edge):
    if edge == "AB":
        return np.kron(op, np.eye(2))
    if edge == "BC":
        return np.kron(np.eye(2), op)
    if edge == "A":
        return np.kron(op, np.eye(8))
    if edge == "B":
        return np.kron(np.eye(2), np.kron(op, np.eye(2)))
    if edge == "C":
        return np.kron(np.eye(8), op)
    raise ValueError(edge)


def project_diagonal(op, basis, labels):
    # Orthogonal projection onto diagonal matrices constant on the labels.
    local = conjugate(basis.conj().T, op).diagonal()
    values = np.array([local[labels == x].mean() for x in labels])
    return conjugate(basis, np.diag(values))


def round_internal(terms, basis):
    # Projection onto C + C + M_2 followed by a common eigenbasis
    # correction for the repeated matrices on B, within this algebra.
    project = np.eye(4)
    project[2:, 2:] = 1
    local = [project * conjugate(basis.conj().T, x) for x in terms]
    initial = max_commutator(local)
    _, vecs = np.linalg.eigh(local[0][2:, 2:])
    w = np.eye(4, dtype=complex)
    w[2:, 2:] = vecs
    return [project_diagonal(x, basis @ w, np.arange(4)) for x in terms], initial


def run(noise, seed):
    rng = np.random.default_rng(seed)
    zmat = np.diag([1., -1.])
    pmat = np.diag([1., -1., 0., 0.])
    qmat = np.diag([0., .5, 1., 1.])
    center = rotation(4, 1.7, rng)
    p, q = (conjugate(center, h) for h in (pmat, qmat))
    # Physical interactions before fixing the controls. A z-dependent
    # on-site term is a term on two spins. The u-dependent terms on B
    # are on three. The two crossed interactions touch no controls.
    pairs = {key: [v + noise * hermitian(8, rng)
                   for v in (g, .45*g + .35*g@g)]
             for key, g in (("AB", np.kron(zmat, p)), ("BC", np.kron(q, zmat)))}
    sides = {(key, z): [(-1)**z * zmat + noise * hermitian(2, rng)]
             for key in ("A", "C") for z in (0, 1)}
    fields = {}
    for u in (0, 1):
        s = np.diag([.1, -.2, 0., 0.]).astype(complex)
        s[2, 3] = (1j)**u
        s[3, 2] = (1j)**(-u)
        s = conjugate(center, s)
        fields[u] = [h + noise * hermitian(4, rng) for h in (s, .5*s+.3*s@s)]

    # Incidence algebras in compatible local tables.
    table_b = [rotation(4, noise, rng) @ center for _ in (0, 1)]
    table_side = {(side, z): rotation(2, noise, rng)
                  for side in ("A", "C") for z in (0, 1)}
    labels = np.array([0, 1, 2, 2])
    output = {}
    residuals = []
    for u, z in product((0, 1), repeat=2):
        b = table_b[u]
        a = table_side["A", z]
        c = table_side["C", z]
        source = {**pairs, "B": fields[u], "A": sides["A", z], "C": sides["C", z]}
        rounded = {"A": [project_diagonal(x, a, np.arange(2)) for x in source["A"]],
                   "C": [project_diagonal(x, c, np.arange(2)) for x in source["C"]],
                   "AB": [project_diagonal(x, np.kron(a, b), np.r_[labels, labels + 3])
                          for x in source["AB"]],
                   "BC": [project_diagonal(x, np.kron(b, c),
                                           np.column_stack([labels, labels+3]).ravel())
                          for x in source["BC"]]}
        rounded["B"], pre = round_internal(source["B"], b)
        x = [embed(op, key) for key in source for op in source[key]]
        y = [embed(op, key) for key in source for op in rounded[key]]
        output[u, z] = rounded
        residuals.append([max_commutator(x), pre, max_commutator(y),
                          max(norm(h-k) for h,k in zip(x, y))])
    for k, words in (("A", [(0,0),(1,0)]), ("C", [(0,1),(1,1)]),
                     ("B", [(1,0),(1,1)])):
        assert all(np.array_equal(h,k0) for h,k0 in
                   zip(output[words[0]][k], output[words[1]][k]))
    # Dependence on both tables appears even though the physical crossing
    # had no controls, illustrating the exact-support limitation.
    p0 = output[0,0]["AB"][0]
    for key in [(1,0),(0,1)]:
        assert norm(output[key]["AB"][0] - p0) > noise / 100
    result = np.max(residuals, axis=0)
    assert result[2] < 1e-12 and result[3] < noise*10
    assert result[0] > noise/20 and result[1] > noise/100
    return result


if __name__ == "__main__":
    print("noise, physical commutator, repeated before, rounded commutator, error")
    for dt in [1e-3, 1e-5, 1e-7]:
        print(dt, *np.max([run(dt, seed) for seed in range(12)], axis=0))
