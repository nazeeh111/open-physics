"""Test the two cubic certificates against the response matrices themselves.

The exact proofs are in check.py and replay.mjs. This extra test uses
NumPy to exercise complex rotations, fourth-label leakage, distinct private
dimensions and arbitrary second responses. The test compares whole forms.
"""

from itertools import product
from pathlib import Path
from runpy import run_path

import numpy as np

data = run_path(str(Path(__file__).with_name("check.py")))
require = data["check"]
s = 5.1970424992900875
g = 4 / (s - 1)
t = 2 / s


def word(i, a):
    k, j, r = (i, a, a) if a < 2 else (1 - i, i, 1 - i) if a == 2 else (i, i, 1 - i)
    return 4 * k + 2 * j + r


def random_u(rng, d):
    z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    q, r = np.linalg.qr(z)
    return q * np.exp(1j * np.angle(r.diagonal()))


def generate(rng, m, mode):
    I = np.eye(m)
    U = [I for _ in range(8)]
    if mode != 0:
        for a, i in ((0, 1), (1, 0), (3, 1)):
            U[word(i, a)] = random_u(rng, m)
    C = np.zeros((2, 8, m, 4 * m), complex)
    if mode < 2:
        for i, a in product(range(2), range(4)):
            w = word(i, a)
            k = (w & 1) + ((w & 2) << 1) + ((w & 4) >> 1)
            C[i, k, :, a * m : (a + 1) * m] = I
    else:
        C = random_u(rng, 8 * m).reshape(8, m, 2, 4 * m).transpose(2, 0, 1, 3)
    return U, C


def compare(rng, m, n, mode, tables):
    U, C = generate(rng, m, mode)
    V, D = generate(rng, n, mode)
    h = m * n
    w = 16 * h
    P = np.zeros((2, 2, 8, 8, h, 2 * w), complex)
    Q = np.zeros_like(P)
    Z = np.zeros((272, h, 2 * w), complex)
    T = np.zeros((305, h, 2 * w), complex)
    Z[:16, :, :w] = np.eye(w).reshape(16, h, w)
    pairs = [(a, i) for a in range(4) for i in range(2) if (a, i) != (2, 1)]
    for i, j in product(range(2), repeat=2):
        for a, b in product(range(4), repeat=2):
            k, l = word(i, a), word(j, b)
            r = 7 * pairs.index((a, 0 if a == 2 else i)) + pairs.index(
                (b, 0 if b == 2 else j)
            )
            T[r] = np.kron(U[k], V[l]) @ Z[4 * a + b]
            P[i, j, k, l] = T[r]
        for k, l in product(range(8), repeat=2):
            Q[i, j, k, l, :, w:] = np.kron(C[j, k], D[i, l])
            u = 128 * i + 64 * j + 8 * k + l
            T[49 + u] = Q[i, j, k, l]
            Z[16 + u] = np.kron(U[k], V[l]).conj().T @ Q[i, j, k, l]

    def pull(Y, B):
        return Y.reshape(-1, 2 * w).conj().T @ (B @ Y.reshape(len(Y), -1)).reshape(
            -1, 2 * w
        )

    def gram(X):
        x0 = X.reshape(-1, 2 * w)
        return x0.conj().T @ x0

    def contract(M):
        R = M.reshape(2, 2, 2, 2, 2, 2, 2, 2, h, 2 * w)
        E = np.einsum("ijijaklbnw->aklbnw", R)
        F = np.einsum("ijklajibnw->klabnw", R)
        return E, F

    def endpoints(M):
        E, F = contract(M)
        return g / 4 * (gram(E) + gram(F))

    def form(actual):
        PQ = actual.reshape(-1, 2 * w).conj().T @ Q.reshape(-1, 2 * w)
        return s * np.eye(2 * w) - PQ - PQ.conj().T - endpoints(actual + Q)

    E, F = contract(P + Q)
    E = E.reshape(2, 8, h, 2 * w)
    F = F.reshape(8, 2, h, 2 * w)
    indices = [[], []]
    L = Q - 1.2 * P
    for i, j, k, l in product(range(2), range(2), range(8), range(8)):
        left = [word(i, a) for a in range(4)]
        right = [word(j, a) for a in range(4)]
        if k not in (1, 6) and l not in (1, 6):
            continue
        if k not in [*left, 1, 6] or l not in [*right, 1, 6]:
            continue
        off = int(k not in left or l not in right)
        indices[off].append(128 * i + 64 * j + 8 * k + l)
        if k // 2 == 2 * i + j:
            L[i, j, k, l] += g / 4 * E[k % 2, l]
        if l // 2 == 2 * j + i:
            L[i, j, k, l] += g / 4 * F[k, l % 2]
    require(list(map(len, indices)) == [28, 36], "partition")

    def cut(B, j):
        return B.reshape(256, h, 2 * w)[indices[j]]

    X2 = gram(cut(P, 0))
    Y = [gram(cut(L, j)) for j in range(2)]
    original = form(P)
    dev = [0.0, 0.025, 0.04, 0.05, 0.06, 0.26][mode]

    # Independent random rotations at the two fourth words. The diagonal
    # blocks are positive, so P is the reference chosen by polar decomposition.
    def completion(d):
        c = np.sqrt(1 - dev**2)
        D = random_u(rng, d) * dev
        out = np.eye(8 * d, dtype=complex)
        cols = np.r_[d : 2 * d, 6 * d : 7 * d]
        out[np.ix_(cols, cols)] = np.block(
            [[c * np.eye(d), -D], [D.conj().T, c * np.eye(d)]]
        )
        require(np.max(abs(out.conj().T @ out - np.eye(len(out)))) < 1e-13, "unitary")
        return out.reshape(8, d, 8, d)

    new = np.einsum(
        "uakb,vsld,ijklbdr->ijuvasr",
        completion(m),
        completion(n),
        P.reshape(2, 2, 8, 8, m, n, 2 * w),
        optimize=True,
    ).reshape(P.shape)
    delta = new - P
    require(np.max(abs(gram(new) - gram(P))) < 2e-12, "norm conservation")
    Dc, Do = [cut(delta, j) for j in range(2)]
    require(np.max(abs(gram(Dc) + gram(Do) - gram(delta))) < 2e-12, "support")
    # Check the exact quadratic identity for the changed first response.
    temp = sum(
        cut(delta, j).reshape(-1, 2 * w).conj().T @ cut(L, j).reshape(-1, 2 * w)
        for j in range(2)
    )
    changed = form(new)
    pred = original - temp - temp.conj().T + 1.2 * gram(delta) - endpoints(delta)
    err = float(np.max(abs(pred - changed)))
    require(err < 2e-10, "perturbation identity")
    for name, (H, q, r0, h0) in tables.items():
        got = pull(Z, H[0]) + pull(T, H[1])
        expected = original - q * X2 - r0 * Y[0] - h0 * Y[1]
        err = max(err, float(np.max(abs(got - expected))))
        require(err < 2e-10, ("pullback", name, err))
        require(
            np.linalg.eigvalsh(got)[0] > -2e-10, "certificate on physical responses"
        )
        extra = q * X2 - gram(Dc) / r0 - gram(Do) / h0
        low = np.linalg.eigvalsh(extra)[0]
        if mode <= 3 or (mode == 4 and name == "split"):
            require(low > -2e-10, "branch should pass")
            require(np.linalg.eigvalsh(changed)[0] > -2e-10, "bound")
        else:
            require(low < -0.0001, "control should fail")
    if mode == 0:
        require(abs(np.linalg.eigvalsh(changed)[0]) < 1e-10, "missed equality")
    return err


def main():
    tables = {}
    for name, (_, a, b, c) in data["TABLES"].items():
        H = [np.zeros((d, d)) for d in (272, 305)]
        for (k, i, j), z in data["matrix"](data["load"](name), (a, b, c)).items():
            x, y, u = map(float, z.v)
            H[k][i, j] = x + t * (y + t * u)
        tables[name] = (H, float(a), float(b), float(c))
    rng = np.random.default_rng(17002)
    out = [
        compare(rng, m, n, r, tables)
        for m, n in [(1, 1), (1, 2), (2, 1), (2, 2)]
        for r in range(6)
    ]
    print("24 physical tests and two tables. Largest entry discrepancy", max(out))
    print("The four equality examples and all twelve negative budget controls passed.")


if __name__ == "__main__":
    main()
