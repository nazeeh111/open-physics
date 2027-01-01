"""Finite matrix checks for the entropy deficit paper. Run with python3.13 -B."""

from itertools import product
from math import comb, log, log1p, sqrt

import numpy as np

if not __debug__:
    raise SystemExit("Run without Python optimization so that assertions are active.")

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]])
Z = np.array([[1, 0], [0, -1]], dtype=complex)
LETTERS = (I2, X, Y, Z)
TARGET = 4873 / 20000


def adj(x):
    return x.conj().swapaxes(-2, -1)


def close(left, right, tol=2.0e-10):
    np.testing.assert_allclose(left, right, rtol=tol, atol=tol)


def entropy(state):
    eigen = np.linalg.eigvalsh(state)
    assert eigen.min() >= -1.0e-10
    eigen = eigen[eigen > 1.0e-14]
    return -sum(eigen * np.log(eigen))


def matlog(state):
    eigen, unitary = np.linalg.eigh(state)
    assert eigen.min() > 0
    return (unitary * np.log(eigen)) @ adj(unitary)


def paulis(n):
    labels = np.array(list(product(range(4), repeat=n)))
    words = []
    for word in labels:
        matrix = np.ones((1, 1))
        for i in word:
            matrix = np.kron(matrix, LETTERS[i])
        words.append(matrix)
    return labels, np.array(words)


def probabilities(labels, q):
    law = np.array([1 - q, q / 3, q / 3, q / 3])
    return np.prod(law[labels], axis=1)


def amplitudes(basis, words, prob):
    # Output layout is (reference, receiver, environment).
    d, k = basis.shape
    T = (words @ basis).transpose(2, 1, 0) * np.sqrt(d * prob)
    return T.reshape(k * d, len(prob))


def receiver(A, d):
    k = A.shape[0] // d
    return A.reshape(k, d, k, d).trace(axis1=0, axis2=2)


def output(basis, words, prob):
    d = basis.shape[0]
    T = amplitudes(basis, words, prob)
    return T @ adj(T) / d


def info(d, state):
    return entropy(receiver(state, d)) - entropy(state)


def random_code(rng, d, k):
    z = rng.normal(size=(d, k)) + 1j * rng.normal(size=(d, k))
    return np.linalg.qr(z)[0]


def determinant_test(vector, words, prob, q):
    """Reconstruct the phase damping argument with an unbiased first axis."""
    d = len(vector)
    d2 = d // 2
    t = 1 - 4 * q / 3
    split = vector.reshape(2, d2)
    _, change = np.linalg.eigh(split @ adj(split))
    z = (adj(change) @ split).reshape(d, 1)
    exact = output(z, words, prob)
    logdet = np.linalg.slogdet(d * exact)[1] / d
    n = d.bit_length() - 1
    assert logdet >= 0.5 * n * log(1 - t * t) - 2.0e-10
    # The first letter indices run in blocks of d^2/4. Apply all later noise.
    rest = output(z, words[: d2**2], prob[: d2**2] / (1 - q))

    def lifted(pauli):
        return np.kron(pauli, np.eye(d2))

    averaged = np.zeros_like(exact)
    for axis in (X, Y):
        P = lifted(axis)
        branch = (1 + t) * rest / 2 + (1 - t) * P @ rest @ P / 2
        _, basis = np.linalg.eigh(axis)
        transform = lifted(basis)
        blocks = adj(transform) @ branch @ transform
        left, right = 2 * blocks[:d2, :d2], 2 * blocks[d2:, d2:]
        close(np.trace(left), 1)
        close(np.trace(right), 1)
        predicted = (
            np.linalg.slogdet(d2 * left)[1]
            + np.linalg.slogdet(d2 * right)[1]
            + d2 * log(1 - t * t)
        )
        assert np.linalg.slogdet(d * blocks)[1] >= predicted - 1.0e-9
        averaged += branch / 2
    f = 2 * t / (1 + t)
    post = (1 + f) * averaged / 2 + (1 - f) * lifted(Z) @ averaged @ lifted(Z) / 2
    close(post, exact)


def projection_test(G, labels, words, prob):
    d = words.shape[-1]
    n = labels.shape[1]
    k = G.shape[0] // d
    # For a product law the largest possible one-site weight ratio is read from
    # words with all letters except the last fixed to zero.
    kappa = prob[:4].max() / prob[:4].min()
    val, U = np.linalg.eigh(G @ adj(G))
    L = (U * np.log(val)) @ adj(U)
    ref = L.reshape(k, d, k, d).trace(axis1=1, axis2=3) / d
    centered = np.linalg.eigvalsh(L - np.kron(ref, np.eye(d)))
    for a in (-0.8, -0.1, 0.1, 0.8):
        assert (
            np.exp(a * centered).mean()
            <= np.exp(n * (a * log(kappa)) ** 2 / 2) + 2.0e-10
        )

    # Use the top d eigenvectors to test the right-inverse bound at finite size.
    Pi = U[:, -d:] @ adj(U[:, -d:])
    eye = np.eye(k * d)
    for i in np.flatnonzero((labels != 0).sum(axis=1) == 1):
        P = words[i]
        W = np.kron(np.eye(k), P)
        target = np.arange(d * d) ^ i
        phases = np.einsum("wij,wij->w", words[target].conj(), P @ words) / d
        close(abs(phases), np.ones(d * d))
        factors = phases * np.sqrt(prob / prob[target])
        assert abs(factors).max() <= sqrt(kappa) + 1.0e-10
        close(W @ G, G[:, target] * factors)
        if kappa > 1.01:
            assert np.linalg.norm(W @ G - G[:, target] * phases) > 0.01
        assert np.linalg.norm(L - W @ L @ W, 2) <= log(kappa) + 1.0e-8
        off = (eye - Pi) @ W @ Pi
        assert np.linalg.norm(off, 2) <= sqrt(kappa * val[-d - 1] / val[-d]) + 1.0e-10

    # All Pauli words are used in the variance identity, not just generators.
    middle = Pi[:d, d : 2 * d]
    for block in (
        Pi[:d, :d],
        (middle + adj(middle)) / 2,
        (middle - adj(middle)) / (2j),
    ):
        center = np.median(np.linalg.eigvalsh(block))
        for width in (0.01, 0.4):
            f = np.linalg.inv(np.eye(d) - 1j * (block - center * np.eye(d)) / width)
            comm = f @ words - words @ f
            close(comm, (1j / width) * f @ (block @ words - words @ block) @ f)
            var = np.linalg.norm(f, "fro") ** 2 / d - abs(np.trace(f) / d) ** 2
            close((abs(comm) ** 2).sum() / (d**3), 2 * var)


def environment_test(basis, words, prob, lam):
    """Check (15) and its rank-two compression using the very same effect."""
    d, k = basis.shape
    T = amplitudes(basis * np.sqrt(lam), words, prob) / sqrt(d)
    joint = T @ adj(T)
    mu = (adj(T) @ T).T
    rho = receiver(joint, d)
    K = np.kron(np.eye(k), rho)
    F = entropy(joint) - entropy(rho)
    a, U = np.linalg.eigh(joint)
    b, V = np.linalg.eigh(K)
    overlap = abs(adj(U) @ V) ** 2
    log_ratio = np.log(a[:, None] / b)
    s = 0.02
    mgf = (a[:, None] * overlap * np.exp(s * log_ratio)).sum()
    r = (overlap * np.exp(log_ratio)).sum(axis=1)
    close(sum(r), d)
    # Environment is the transpose of the column Gram matrix.
    E = ((adj(T) @ U) / np.sqrt(a)).conj()
    close((E * a) @ adj(E), mu)
    M = (E * np.minimum(r, 1)) @ adj(E)
    assert np.trace(M).real <= d + 1.0e-8
    B = np.eye(d * d) - M
    # Evaluate tr mu B^2 through its thin factor.
    penalty = np.linalg.norm(T @ B.T, "fro") ** 2
    close(penalty, a @ np.maximum(1 - r, 0) ** 2)
    assert F + (mgf - 1) / s >= s / 2 * penalty - 1.0e-9
    weights = np.arange(1, k + 1) * (lam - np.r_[lam[1:], 0])
    close(sum(weights[1:]), 1 - lam[0] + lam[1])
    contributions = []
    for j in range(1, k + 1):
        W = amplitudes(basis[:, :j], words, prob) / sqrt(d * j)
        contributions.append(np.linalg.norm(W @ B.T, "fro") ** 2)
    close(penalty, weights @ np.array(contributions))
    two = amplitudes(basis[:, :2], words, prob) / sqrt(2 * d)
    smallest = np.linalg.eigvalsh(two @ adj(two))[0]
    assert contributions[1] >= d * smallest / 2 - 1.0e-10
    assert penalty >= (1 - lam[0]) * (d * d * min(prob)) / 4 - 1.0e-9
    return F


def mixture_test(labels, words, prob, q, basis, lam, F):
    n = labels.shape[1]
    d = basis.shape[0]
    eps = q / (16 * n)
    p1 = probabilities(labels, q - eps)
    a = 1 - (1 - eps / q) ** n
    remainder = (p1 - (1 - 2 * a) * prob) / (2 * a)
    close(sum(remainder), 1)
    assert min(remainder - prob / 2) >= -1.0e-12
    base = output(basis[:, :1], words, remainder)
    assert min(np.linalg.eigvalsh(base)) >= 0.5 * (2 * q / 3) ** n - 1.0e-10
    ic_T = info(d, output(basis * np.sqrt(lam), words, remainder))
    ic_new = info(d, output(basis * np.sqrt(lam), words, p1))
    assert ic_T <= (1 - lam[0]) * (log(d) + log(2) + n * log(3 / (2 * q))) + 1.0e-9
    assert ic_new <= -(1 - 2 * a) * F + 2 * a * ic_T + 1.0e-9


def opposite_words(words, prob, q):
    d = words.shape[-1]
    n = d.bit_length() - 1
    p = 2 * q / 3
    t = 1 - 2 * p
    a = 1 - p
    constant = np.eye(d)[:, [0, -1]]
    joint = output(constant / sqrt(2), words, prob)
    C = sum(
        comb(n, j) * a ** (n - j) * p**j * log1p((p / a) ** (n - 2 * j))
        for j in range(n + 1)
    )
    z = (t / a) ** n
    correction = a**n * ((1 + z) * log1p(z) + (1 - z) * log1p(-z)) / 2
    close(-info(d, joint), C - correction)
    if q < 0.7:
        assert abs(-info(d, joint) - C) > 1.0e-7
    first = d * output(constant[:, :1], words, prob)
    close(np.linalg.slogdet(first)[1] / d, n * log(1 - t * t) / 2)


def main():
    rng = np.random.default_rng(1773)
    count = 0
    for n in range(1, 5):
        labels, words = paulis(n)
        d = 2**n
        for q in (TARGET, 0.25, 0.35, 0.75):
            prob = probabilities(labels, q)
            opposite_words(words, prob, q)
            for near_pure in (False, True):
                k = 3 if near_pure and n >= 3 else 2
                basis = random_code(rng, d, k)
                determinant_test(basis[:, 0], words, prob, q)
                # Nonorthogonal coordinates exercise the stacked-matrix case.
                change = np.eye(k, dtype=complex)
                change[0, 1] = 0.32 + 0.13j
                G = amplitudes(basis @ change, words, prob)
                projection_test(G, labels, words, prob)
                lam = np.sort(rng.exponential(size=k))[::-1]
                if near_pure:
                    lam[0] *= 1.0e3
                lam /= sum(lam)
                F = environment_test(basis, words, prob, lam)
                mixture_test(labels, words, prob, q, basis, lam, F)
                count += 1
        law = np.array([0.68, 0.14, 0.12, 0.06])
        prob = np.prod(law[labels], axis=1)
        basis = random_code(rng, d, 2)
        G = amplitudes(basis, words, prob)
        projection_test(G, labels, words, prob)
        t = np.max(abs(2 * (law[0] + law[1:]) - 1))
        rho = d * output(basis[:, :1], words, prob)
        assert np.linalg.slogdet(rho)[1] / d >= 0.5 * n * log(1 - t * t) - 1.0e-10
    print(f"All {count} depolarizing and four anisotropic Pauli matrix cases passed.")


if __name__ == "__main__":
    main()
