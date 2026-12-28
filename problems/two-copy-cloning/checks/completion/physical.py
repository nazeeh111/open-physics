"""Compare the certificate to joint response matrices over the complex numbers.

Requires NumPy. These tests use every free input at once for each
response pair. The independent exact tests are in check.py and replay.mjs.
"""

from itertools import product
from pathlib import Path
from runpy import run_path

import numpy as np

implementation = run_path(str(Path(__file__).with_name("check.py")))
require = implementation["check"]
s = 5.1970424992900875
t = 2 / s
g = 4 / (s - 1)
bits = range(2)
labels = range(4)
words = range(8)


def star(M):
    return M.conj().T


def gram(X):
    Y = X.reshape(-1, X.shape[-1])
    return star(Y) @ Y


def err(M):
    return float(np.max(np.abs(M)))


def randu(rng, n):
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    u, diag = np.linalg.qr(z)
    return u * np.exp(1j * np.angle(diag.diagonal()))


def ordered(i, a):
    h, k, r = (i, a, a) if a < 2 else (1 - i, i, 1 - i) if a == 2 else (i, i, 1 - i)
    return 4 * h + 2 * k + r


def local(rng, m, case, bob):
    # A local inverse insertion map followed by a fourth-label unitary.
    I = np.eye(m)
    W = np.eye(8 * m, dtype=complex).reshape(8, m, 8, m)
    C = np.zeros((2, 8, m, 4, m), complex)
    B = np.zeros_like(C)
    for i, a in product(bits, labels):
        h = ordered(i, a)
        B[i, h, :, a, :] = I
        b = int(not bob and case == 1)
        r = ordered(i ^ b, a)
        out = ((r & 4) >> 1) + ((r & 2) << 1) + (r & 1)
        C[i, out ^ (4 if bob else 3) if case == 1 else out, :, a, :] = I
    if case == 1:
        W[1, :, 1, :] = W[6, :, 6, :] = 0
        W[1, :, 6, :] = W[6, :, 1, :] = I
    if case >= 2:
        for r in (3, 4):
            W[r, :, r, :] = randu(rng, m)
        if case == 2:
            L = np.kron(np.array([[0.8, -0.6], [0.6, 0.8]]), I)
        else:
            L = randu(rng, 2 * m)
        for h, r in product(bits, repeat=2):
            W[5 * h + 1, :, 5 * r + 1, :] = L.reshape(2, m, 2, m)[h, :, r, :]
        C = randu(rng, 8 * m).reshape(8, m, 2, 4, m).transpose(2, 0, 1, 3, 4)
    U = W.reshape(8 * m, 8 * m)
    require(err(star(U) @ U - np.eye(8 * m)) < 1e-12, "unitary")
    X = np.eye(4 * m).reshape(4, m, 4 * m)
    pre = B.reshape(2, 8 * m, 4 * m)
    A = U @ pre
    post = C.reshape(2, 8 * m, 4 * m)
    for V in [A, post]:
        T = np.hstack(V)
        require(err(T @ star(T) - np.eye(8 * m)) < 1e-12, "insertion")
    q = np.concatenate(
        (
            (star(U) @ post).reshape(2, 8, m, 4 * m),
            post.reshape(2, 8, m, 4 * m)[:, [3, 4, 1, 6]],
        ),
        axis=1,
    )
    a = A.reshape(2, 8, m, 4 * m)
    p = np.stack([*X, a[0, 3], a[1, 4], a[0, 1], a[0, 6], a[1, 1], a[1, 6]])
    return A, post, p, q


def product_table(x, y):
    return np.einsum("aij,bkl->abikjl", x, y, optimize=True).reshape(
        len(x) * len(y), x.shape[1] * y.shape[1], -1
    )


def mixed_rows(A, B, C, D, m, n):
    # Full rows from local isometries in Alice and Bob coordinates.
    u, v = 16 * m * n, 8 * 8 * m * n
    T = np.zeros((2, 2, v, 2 * u), complex)
    for i, j in product(bits, repeat=2):
        T[i, j, :, :u] = np.kron(A[i], B[j])
        T[i, j, :, u:] = np.kron(C[j], D[i])
    return T


def endpoint_rows(m, n):
    # Row isometry with endpoint inputs in canonical order (r1,r2,private A,private B).
    u = 16 * m * n
    H = np.zeros((2, 2, 8, m, 8, n, 2 * u), complex)
    for i, j, k, l, a, b, r, v in product(
        bits, bits, bits, bits, bits, bits, range(m), range(n)
    ):
        idx = (((2 * k + l) * 2 + a) * m + r) * 2 * n + b * n + v
        H[i, j, 4 * i + 2 * j + a, r, 4 * l + 2 * k + b, v, idx] = 1
        H[i, j, 4 * k + 2 * l + a, r, 4 * j + 2 * i + b, v, idx + u] = 1
    H = H.reshape(-1, 2 * u)
    I = np.eye(u)
    require(err(gram(H) - np.block([[4 * I, I], [I, 4 * I]])) < 1e-12, "endpoint order")
    return H


def exercise(rng, m, n, case, H, codes):
    A, C, X, R = local(rng, m, case, False)
    B, D, Y, S = local(rng, n, case, True)
    k = m * n
    u = 16 * k
    T = mixed_rows(A, B, C, D, m, n).reshape(-1, 2 * u)
    O = endpoint_rows(m, n)
    E = star(O) @ T
    expected = (s + 4) * np.eye(2 * u) - gram(T) - g / 4 * gram(E)
    Z = np.zeros((676, k, 2 * u), complex)
    Z[:100, :, :u] = product_table(X, Y)
    for i, j in product(bits, repeat=2):
        start = 100 + (2 * i + j) * 144
        Z[start : start + 144, :, u:] = product_table(R[j], S[i])
    direct = Z.reshape(-1, 2 * u)
    got = star(direct) @ (H @ Z.reshape(676, -1)).reshape(-1, 2 * u)
    gap = gram(Z[codes])
    residual = err(got + gap / 20 - expected)
    require(residual < 2e-10, ("full matrix", m, n, case, residual))
    require(np.linalg.eigvalsh(got)[0] > -2e-10, "certificate sign")
    G = gram(np.column_stack((O, T)))
    eig = float(np.linalg.eigvalsh(G)[-1])
    require(eig <= s + 4 + 1e-10, "score")
    if case < 2:
        # The two sparse equality inputs differ on both the first two labels and the last two.
        h = np.eye(k)[0].reshape(m, n)
        x = np.zeros((4, m, 4, n))
        x[0, :, case, :] = x[1, :, 1 - case, :] = h
        x[case + 2, :, case + 2, :] = t * h
        y = np.zeros_like(x)
        y[0, :, 0, :] = y[1, :, 1, :] = h
        y[2, :, 2, :] = t * h
        v = np.r_[x.ravel(), y.ravel()]
        b = E @ v / (s - 1)
        require(err(b[:u] - b[u:]) < 1e-11, "equal endpoints")
        r = np.r_[b, v]
        require(err(G @ r - (s + 4) * r) < 1e-10, "attainment")
        require(err(gap @ v) < 1e-10, "vanishing loss")
        require(abs(eig - s - 4) < 1e-10, "maximum")
        require(abs(np.linalg.norm(x[3, :, 3, :]) - case * t) < 1e-10, "fourth mass")
    if case >= 2:
        bad = Z.copy()
        bad[244:388], bad[388:532] = Z[388:532], Z[244:388]
        test = star(bad.reshape(-1, 2 * u)) @ (H @ bad.reshape(676, -1)).reshape(
            -1, 2 * u
        )
        require(err(test - got) > 1.0e-4, "undetected interchange")
    return residual


def coherent(rng, n):
    """Superpose the two types of equality input and rotate the spectator bases."""

    phase = rng.uniform(-np.pi, np.pi, n)

    def both_sides(bob):
        pairs = [local(rng, 1, r % 2, bob)[:2] for r in range(n)]
        for r, (_, post) in enumerate(pairs):
            for i in bits:
                power = (i - 1 if r % 2 else -i) if bob else i
                post[i, :, 2] *= np.exp(1j * phase[r] * power)
        rotation = np.stack([randu(rng, n) for _ in bits])
        matrices = []
        for input_index in bits:
            W = np.zeros((2, 8, n, 4, n), complex)
            for k, r in product(words, range(n)):
                W[:, k, :, :, r] = (
                    np.outer(rotation[k % 2, :, r], np.ones(4))
                    * pairs[r][input_index][:, k, None, :]
                )
            W = W.reshape(2, 8 * n, 4 * n)
            require(err(gram(np.hstack(W)) - np.eye(8 * n)) < 1e-12, "coherent unitary")
            matrices.append(W)
        return matrices

    A, C = both_sides(False)
    B, D = both_sides(True)
    x = np.zeros((4, n, 4, n), complex)
    y = np.zeros_like(x)
    amp = rng.normal(size=n) + 1j * rng.normal(size=n)
    amp /= np.linalg.norm(amp)
    for r, a in enumerate(amp):
        b = r % 2
        x[0, r, b, r] = x[1, r, 1 - b, r] = a
        x[b + 2, r, b + 2, r] = a * t
        y[0, r, 0, r] = y[1, r, 1, r] = a
        y[2, r, 2, r] = a * t
    v = np.r_[x.ravel(), y.ravel()]
    T = mixed_rows(A, B, C, D, n, n).reshape(-1, 32 * n * n)
    O = endpoint_rows(n, n)
    e = star(O) @ (T @ v) / (s - 1)
    state = O @ e + T @ v
    check = np.r_[star(O) @ state, star(T) @ state] - (s + 4) * np.r_[e, v]
    require(err(check) < 1e-10, "superposition")
    target = np.sort(np.outer(np.abs(amp), [1, 1, t]).ravel())
    for a in (x, y):
        sv = np.linalg.svd(a.reshape(4 * n, 4 * n), compute_uv=False)
        require(
            err(np.sort(sv) - np.r_[np.zeros(n), target]) < 1e-11, "Schmidt triples"
        )
    return err(check)


def main():
    c, _ = implementation["load"]()
    H = np.zeros((676, 676))
    for (i, j), entry in implementation["comparison"](c).items():
        a, b, d = map(float, entry.v)
        H[i, j] = a + t * (b + t * d)
    rng = np.random.default_rng(281227)
    codes = [2, 3, 12, 13, 20, 21, 23, 30, 31, 32, 36, 39, 63, 93]
    require(sorted(implementation["lost"]()) == codes, "loss terms")
    values = [
        exercise(rng, m, n, case, H, codes)
        for m, n in [(1, 1), (1, 2), (2, 1), (2, 2)]
        for case in range(6)
    ]
    print("Physical checks", len(values), "maximum entry discrepancy", max(values))
    print("Eight equality inputs and 16 tests with exchanged bits passed.")
    print(
        "Two phased superpositions and their Schmidt triples. Maximum residual",
        max(coherent(rng, n) for n in (2, 3)),
    )


if __name__ == "__main__":
    main()
