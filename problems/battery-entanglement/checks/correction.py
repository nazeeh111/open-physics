"""Numerical checks of the asymptotic argument's finite identities, NumPy 2+."""

from functools import reduce
from itertools import product
from math import comb, log2

import numpy as np
from clifford import A, L, bound, close, generators


def entropy(p):
    positive = p[p > 0]
    return -np.dot(positive, np.log2(positive))


def fields():
    d = 0.70
    bound((A - L) / A**2, 1 / (4 * d), "central chord")
    bound(4 * d / 3, A, "interior Gaussian")
    u = np.linspace(0, 1, 10001)
    h = L * u**2 + (d - L) * u**2 * (1 - u**2)
    bound(h, d * u**2, "middle profile")
    bound(h[u >= 2 / 3], L + A * (u[u >= 2 / 3] - 1), "outer profile")


def paired(n):
    # Radial reduction of nW on even weights 0,2,..., assuming an occupation-diagonal marginal.
    k = np.arange(0, min(n + 1, 31), 2, dtype=float)
    j = k[:-1]
    b = np.sqrt((j + 1) * (j + 2) * (n - j) * (n - j - 1)) / n
    m = np.diag(1 + 2 * k * (n - k) / n) + np.diag(b, 1) + np.diag(b, -1)
    l = np.array([log2(comb(n, int(t))) for t in k])

    def objective(x):
        return x @ m @ x - entropy(x * x) - x**2 @ l

    x = 0.04**k
    x /= np.linalg.norm(x)
    for _ in range(3000):
        candidate = (m @ x) / (objective(x) + l - np.log2(x * x))
        candidate /= np.linalg.norm(candidate)
        if np.linalg.norm(candidate - x) < 1e-15:
            break
        x = candidate
    c = objective(x)
    p = x * x
    loss = l - np.log2(p)
    close(m @ x, (loss + c) * x, "radial stationarity")
    mean = p @ loss
    close(
        np.linalg.norm(m @ x - (mean + c) * x) ** 2,
        p @ ((loss - mean) ** 2),
        "stationary variance",
    )
    f = np.cos(k + 0.1)
    f -= f @ p

    def shift(t):
        y = x * (1 + t * f)
        return objective(y / np.linalg.norm(y))

    step = 1e-3
    second = (shift(step) + shift(-step) - 2 * shift(0)) / (2 * step**2)
    correct = 2 / L * p @ (f * f) - 0.5 * np.sum(
        m * np.outer(x, x) * (f[:, None] - f[None, :]) ** 2
    )
    bound(correct, 0, "second derivative sign")
    bound(abs(second - correct), 1e-6, "second derivative formula")
    # Rank-one product energy is one in these units. Finite optimizers can exceed it.
    bound(1, c, "paired lower example")
    return c


def random_unitary(rng, d):
    return np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))[0]


def spin(n, odd, rng):
    d = 2**n
    g = generators(n, 1)[0]
    if odd:
        g = np.concatenate((g, [(1j**n) * reduce(np.matmul, g)]))
    m = len(g)
    v = random_unitary(rng, d)
    p = np.exp(rng.normal(scale=4, size=d))
    p /= p.sum()
    x = np.sqrt(p)
    l = -np.log2(p)
    coeff = (v * x) @ v.conj().T

    def act(y):
        return np.mean(g @ y @ g, axis=0)

    def square(y):
        return np.vdot(act(y), act(y)).real

    products = (g[:, None] @ g[None, :]).reshape(-1, d, d)
    mat = n * np.mean(abs(v.conj().T @ products @ v) ** 2, axis=0)
    close(x @ mat @ x, n * square(coeff), "positive compression")
    close(mat.sum(axis=1), n, "row sums")
    bound(np.sum(mat**2, axis=1), 64, "fourth moment row estimate")
    # Test Parseval reduction of the top 3 by 3 submatrix.
    rank = min(3, d)
    restrictions = 1j * (v[:, :rank].conj().T @ products @ v[:, :rank]).reshape(
        m, m, rank, rank
    )
    pairs = np.triu_indices(m, 1)
    h = restrictions[pairs].reshape(len(pairs[0]), -1)
    q, s, _ = np.linalg.svd(
        np.concatenate([h.real, h.imag], axis=1), full_matrices=False
    )
    q = q[:, s > 1e-9]
    t = 1j * np.einsum("ab,aij->bij", q, (g[:, None] @ g[None, :])[pairs]) / np.sqrt(n)
    small = v[:, :rank].conj().T @ t @ v[:, :rank]
    close(
        mat[:rank, :rank],
        n / m * np.eye(rank) + 2 * n**2 / m**2 * (abs(small) ** 2).sum(axis=0),
        "Parseval",
    )
    for _ in range(5):
        h = rng.normal(size=len(t))
        bound(
            np.linalg.norm(np.einsum("a,aij->ij", h, t), 2),
            np.linalg.norm(h),
            "skew unit ball",
        )
    angle = np.clip(2 * l / n - 0.5, 0, 1) * np.pi / 2
    masks = [np.cos(angle), np.sin(angle)]
    mass = np.array([p @ (f * f) for f in masks])
    split = sum(mass[j] * entropy(p * f * f / mass[j]) for j, f in enumerate(masks))
    before = entropy(p)
    after = (
        split
        + entropy(mass)
        - sum(p[i] * entropy(np.array([f[i] ** 2 for f in masks])) for i in range(d))
    )
    close(before, after, "smooth split entropy")
    loss = x @ mat @ x - sum((x * f) @ mat @ (x * f) for f in masks)
    close(
        loss,
        np.sum(mat * np.outer(x, x) * (1 - np.cos(angle[:, None] - angle[None, :]))),
        "smooth split energy",
    )
    # The three independent sign measurements have the majority correlation polynomial.
    e = coeff
    outcomes = 0
    for signs in product((-1, 1), repeat=3):
        a, b, c = signs
        # Averaging over measured indices sends a scalar statistic F(K) to F(K)(1+aK)/2.
        e = coeff
        for s in signs:
            e = (e + s * act(e)) / 2
        outcomes += np.sign(a + b + c) * np.vdot(coeff, act(e)).real
    close(outcomes, (3 * square(coeff) - square(act(coeff))) / 2, "majority of three")
    if odd:
        words = []
        degree = []
        for row in product((0, 1), repeat=m):
            if sum(row) <= n:
                words.append(reduce(np.matmul, g[np.array(row, dtype=bool)], np.eye(d)))
                degree.append(sum(row))
        words = np.array(words)
        degree = np.array(degree)
        amplitudes = np.einsum("aij,ij->a", words.conj(), coeff) / np.sqrt(d)
        close(
            abs(amplitudes) ** 2 @ ((1 - 2 * degree / m) ** 2),
            square(coeff),
            "odd word degree",
        )
        flip = np.einsum("a,aij->ij", amplitudes * (-1) ** degree, words) / np.sqrt(d)
        close(
            np.mean(np.linalg.norm(g @ coeff @ g - flip, axis=(1, 2)) ** 2),
            4 * abs(amplitudes) ** 2 @ degree / m,
            "odd reflected norm",
        )


if __name__ == "__main__":
    fields()
    rng = np.random.default_rng(38110)
    for n in range(1, 5):
        for odd in (False, True):
            spin(n, odd, rng)
    for n in (4, 16, 64, 256, 1024, 65536, 2**24):
        print(f"n={n:8}  paired trial nw-S = {paired(n):.9f}")
    print(
        "Checked the compression, endpoint, localization and odd reflection identities."
    )
