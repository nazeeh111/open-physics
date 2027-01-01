"""Independent small-dimensional channel tests with NumPy.

The complex isometries are generated from a fixed seed. Direct tensor
transmission is compared with integer enclosures for the spin calculation.
"""

from fractions import Fraction as F
from itertools import product
from math import prod, sqrt

import numpy as np

from exact import TARGET, finite


def kron(xs):
    out = np.ones((1, 1))
    for x in xs:
        out = np.kron(out, x)
    return out


def adj(x):
    return x.conj().T


def isometry(rng, n, d):
    z = rng.normal(size=(n, d)) + 1j * rng.normal(size=(n, d))
    return np.linalg.qr(z)[0][:, :d]


def check(rng, nin, nout, env, n, d):
    eye = np.eye(nout)
    v = isometry(rng, nout * env, nin).reshape(nout, env, nin)

    def tr(x, y):
        return v[:, :, x] @ adj(v[:, :, y])

    r = tr(0, 0)
    vals, u = np.linalg.eigh(r)
    assert vals.min() > 1e-8
    rinv = (u / np.sqrt(vals)) @ adj(u)
    b = [rinv @ tr(i, 0) @ rinv for i in range(1, nin)]
    m = nin - 1
    gram = np.array([[np.trace(r @ adj(x) @ y) for y in b] for x in b])
    gain = np.linalg.eigvalsh(gram).max()
    ell = [
        [rinv @ tr(i + 1, j + 1) @ rinv - adj(b[j]) @ b[i] for j in range(m)]
        for i in range(m)
    ]
    kappa = max(0.0, np.linalg.eigvalsh(np.block(ell)).max())
    U = isometry(rng, 1 + n * m, d)
    basis = [[0] * n] + [
        [a if j == s else 0 for j in range(n)] for s in range(n) for a in range(1, nin)
    ]
    # Physical step from the original channel isometry, with the environment
    # indices grouped together. No whitening or sparse identities used here.
    tensors = [kron([v[:, :, idx] for idx in word]) for word in basis]
    words = [sum(U[a, i] * tensors[a] for a in range(len(basis))) for i in range(d)]
    raw = np.block([[x @ adj(y) for y in words] for x in words])
    assert np.allclose(np.trace(raw), d)
    iw = np.kron(np.eye(d), kron([rinv] * n))
    whitened = iw @ raw @ iw

    def one(s, x):
        return kron([x if s == j else eye for j in range(n)])

    N = nout**n
    B = [one(s, x) for s in range(n) for x in b]
    Y = [
        U[0, i] * np.eye(N) + sum(U[a + 1, i] * x for a, x in enumerate(B))
        for i in range(d)
    ]
    remainder = np.zeros_like(raw)
    for s in range(n):
        X = U[1 + s * m : 1 + (s + 1) * m, :].T
        J = np.kron(X, np.eye(N))
        L = np.block([[one(s, x) for x in row] for row in ell])
        remainder += J @ L @ adj(J)
    reversed_block = np.block([[adj(y) @ x for y in Y] for x in Y])
    assert np.allclose(whitened, reversed_block + remainder, rtol=1e-8, atol=1e-8)
    upper = sum(adj(x) @ x for x in Y) + kappa * np.eye(N)
    slack = np.kron(np.eye(d), upper) - whitened
    assert np.linalg.eigvalsh(slack).min() > -1e-7
    cost = np.trace(kron([r] * n) @ upper).real
    assert cost <= d * gain + max(0.0, 1 - gain) + kappa + 1e-8
    # Reversing the product in the first term without changing the
    # coincidence correction must be detected by the physical tensor test.
    wrong = np.block([[x @ adj(y) for y in Y] for x in Y])
    assert np.linalg.norm(whitened - wrong - remainder) > 1e-5
    return gain


def direct(d, m, t):
    """Independent physical tensor calculation, for very small sizes only."""
    n = d * m
    t = float(t)
    eye = np.eye(2)
    e = np.array([[0.0, 0.0], [1.0, 0.0]])

    def channel(rho):
        y = rho.copy()
        for i in range(n):
            old = y.reshape((2,) * 2 * n)
            tr = np.trace(old, axis1=i, axis2=n + i)
            mixed = np.moveaxis(np.tensordot(eye / 2, tr, axes=0), (0, 1), (i, n + i))
            y = t * y + (1 - t) * mixed.reshape(2**n, 2**n)
        return y

    A = [
        sum(
            kron([e if r == j else eye for r in range(n)])
            for j in range(i * m, (i + 1) * m)
        )
        / m**0.5
        for i in range(d)
    ]
    v = [x[:, 0] for x in A]
    assert np.max(np.abs(np.array(v) @ np.array(v).T - np.eye(d))) < 1e-12
    M = sum(x @ x.T for x in A)
    vals, U = np.linalg.eigh(M)
    inv = (U * (1 / np.sqrt(np.where(vals > 1e-11, vals, np.inf)))) @ U.T
    B = [x.T @ inv for x in A]
    fail = np.eye(2**n) - sum(x.T @ x for x in B)
    assert np.max(np.abs(M @ fail)) < 1e-11
    score = 0
    for i, j in product(range(d), repeat=2):
        rho = channel(np.outer(v[i], v[j]))
        score += np.trace(B[i] @ rho @ B[j].T)
        if i == j:
            score += np.trace(fail @ rho) / d
    return score / (d * d)


def schmidt(rng):
    # Compare the weighted Hilbert--Schmidt expression with both the
    # dilation and the optimal rank-one form in matrix coordinates.
    from numpy.linalg import eigh

    for nin, nout, env in ((2, 2, 4), (3, 2, 3), (3, 3, 5)):
        v = isometry(rng, nout * env, nin)
        u = v[:, 0].reshape(nout, env)
        w = v[:, 1].reshape(nout, env)
        x = rng.normal(size=(nout, nout)) + 1j * rng.normal(size=(nout, nout))
        rho = u @ adj(u)
        omega = u.T @ u.conj()
        p, b = eigh(rho)
        q, e = eigh(omega)
        assert min(p) > 1e-8
        # All environmental vectors outside the Schmidt support have
        # zero weight. Remove numerical roundoff before taking powers.
        assert np.max(np.abs(q[: env - nout])) < 1e-12
        q[: env - nout] = 0
        joint = w @ adj(u)
        forward = np.trace(rho @ adj(x) @ x).real
        reverse = np.trace(rho @ x @ adj(x)).real
        for s in (0.11, 0.35, 0.7, 1.0):
            left = (b * p ** (-s / 2)) @ adj(b)
            right = (b * p ** ((s - 1) / 2)) @ adj(b)
            weighted = np.linalg.norm(left @ joint @ right) ** 2
            full = np.kron(left @ left, (e * q**s) @ adj(e))
            actual = (adj(v) @ full @ v)[1, 1]
            assert abs(weighted - actual) < 1e-9
            assert abs((adj(v) @ full @ v)[0, 0] - 1) < 1e-9
            cost = (
                np.linalg.norm(
                    ((b * p ** (s / 2)) @ adj(b))
                    @ x
                    @ ((b * p ** ((1 - s) / 2)) @ adj(b))
                )
                ** 2
            )
            assert cost <= forward ** (1 - s) * reverse**s + 1e-10
            assert abs(np.trace(adj(joint) @ x)) ** 2 <= weighted * cost + 1e-10


def marked_moments():
    """Check the paired transition against an independent occupation sum.

    We restrict to one group. The physical calculation expands a short
    word over the exact position partitions, including its two endpoints.
    The other calculation applies raising and lowering to integer states.
    """
    t = float(TARGET)
    eye = np.eye(2)
    a = (1 + t) / 2
    b = 1 - a
    x = np.array([[0, 0.1 + 0.15j], [1, 0.18j]])
    x -= (a * x[0, 0] + b * x[1, 1]) * eye
    f = np.array([1, 0])
    g = np.array([0, 1])
    # A qubit Stinespring isometry written as two receiver-environment
    # matrices. Their partial traces reproduce both diagonal letters.
    c = t / a
    u0 = np.array([[sqrt(a), 0, 0, 0], [0, 0, sqrt(b), 0]])
    v0 = np.array([[0, 0, 0, sqrt(b)], [sqrt(a) * c, sqrt(a * (1 - c * c)), 0, 0]])
    assert np.allclose(v0 @ adj(u0), t * np.outer(g, f))
    u = kron([u0, u0])
    v = (kron([v0, u0]) + 1j * kron([u0, v0])) / sqrt(2)
    X = (kron([x, eye]) + 1j * kron([eye, x])) / sqrt(2)
    assert abs(np.vdot(u, X @ u)) < 1e-12
    assert abs(np.vdot(u, X @ X @ u)) < 1e-12
    assert abs(np.vdot(v, adj(X) @ u)) < 1e-12
    G = abs(np.vdot(v, X @ u)) ** 2
    P, W = np.linalg.norm(X @ u) ** 2, np.linalg.norm(adj(X) @ u) ** 2
    ratio, delta = W / P, P - W
    assert 0 < G < P and 0 < ratio < 0.4

    def partitions(items):
        if not items:
            yield []
            return
        for part in partitions(items[1:]):
            yield [[items[0]], *part]
            for j, block in enumerate(part):
                yield [*part[:j], [items[0], *block], *part[j + 1 :]]

    def physical(word, m):
        result = 0j
        n = len(word)
        for part in partitions(list(range(n + 2))):
            if any(len(group) == 1 for group in part):
                continue
            if m is None:
                # The constant term as m grows has exactly two letters in
                # every occupied position. Odd words have no such term.
                if len(part) * 2 != n + 2:
                    continue
                term = 1.0
            else:
                term = prod(range(m - len(part) + 1, m + 1)) / m ** ((n + 2) / 2)
            for group in part:
                left = v if group[0] == 0 else u
                vec = v if group[-1] == n + 1 else u
                for pos in reversed(group):
                    if 1 <= pos <= n:
                        vec = (X if word[pos - 1] else adj(X)) @ vec
                term *= np.vdot(left, vec)
            result += term
        return result

    def occupation(word):
        total = 0.0
        for start in range(80):
            amplitude = 1.0
            k = start
            for step in reversed(word):
                if step:
                    k += 1
                    amplitude *= sqrt(delta * k)
                elif k:
                    amplitude *= sqrt(delta * k)
                    k -= 1
                else:
                    amplitude = 0.0
                    break
            if k == start:
                total += (1 - ratio) * ratio**start * amplitude
        return total

    # A separate finite experiment with two paired positions keeps all
    # collisions, including odd words of order m^{-1/2}.
    eta = (np.kron(u, v) + np.kron(v, u)) / sqrt(2)
    joint = eta @ adj(eta)
    field = (np.kron(X, np.eye(4)) + np.kron(np.eye(4), X)) / sqrt(2)
    for level in range(1, 5):
        for word in product((0, 1), repeat=level):
            expected = (1 - G / P) * occupation(word) + (G / P**2) * occupation(
                (0, *word, 1)
            )
            direct_matrix = joint
            for step in word:
                direct_matrix = direct_matrix @ (field if step else adj(field))
            assert abs(physical(word, 2) - np.trace(direct_matrix)) < 1e-11
            assert abs(physical(word, None) - expected) < 1e-10
    print("All 30 marked words pass the finite matrix and limiting occupation checks.")


def main():
    for d, m, t in product([2, 3], [1, 2], [F(0), F(1, 3), F(2, 3), TARGET, F(1)]):
        lo, hi = finite(d, m, t)
        score = direct(d, m, t)
        assert float(lo) - 1e-12 <= score <= float(hi) + 1e-12
    print("All 20 physical tensor scores agree with finite spin calculations.")
    marked_moments()
    rng = np.random.default_rng(143831)
    tests = [(2, 2, 3, 3, 3), (3, 2, 3, 3, 5), (3, 3, 5, 2, 3), (4, 2, 4, 2, 6)]
    values = [check(rng, *test) for test in tests for _ in range(10)]
    schmidt(rng)
    print("All 12 weighted Schmidt comparisons and matrix-order controls passed.")
    print(
        f"{len(values)} channels with invertible blank outputs passed. Range of A is {min(values):.4g} to {max(values):.4g}."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
