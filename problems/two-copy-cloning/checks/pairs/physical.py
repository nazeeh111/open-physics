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
eps = float(implementation["epsilon"])
loss = float(implementation["penalty"])
joint = implementation["joint"]
nx, nz, pk = (18, 16, 100) if joint else (14, 14, 84)
size = nx * nx + 4 * nz * nz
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
    h, k, r = (
        (i, a, a)
        if a < 2
        else (1 - i, i, 1 - i)
        if a == 2
        else (1 - i, 1 - i, i)
        if joint
        else (i, i, 1 - i)
    )
    return 4 * h + 2 * k + r


def put(W, order, U):
    """Apply a block unitary in physical word coordinates."""
    m = W.shape[1]
    inv = np.asarray(order)
    rows = W[inv].reshape(m * len(order), 8 * m)
    W[inv] = (U @ rows).reshape(len(order), m, 8, m)


def normal(rng, n, case):
    if case < 2:
        return np.eye(2 * n)
    L, R = randu(rng, n), randu(rng, n)
    z = eps * (np.ones(n) if case == 2 else rng.uniform(0, 1, n))
    if case == 4:
        z[0] = 0
    if case == 5:
        z[0] = eps
    c, d = np.diag((1 - z * z) / (1 + z * z)), np.diag(2 * z / (1 + z * z))
    F = R @ d @ star(L)
    require(
        np.linalg.norm(F, ord=2) <= 2 * eps / (1 + eps**2) + 1.0e-12,
        "switching amplitude",
    )
    return np.block([[L @ c @ star(L), -star(F)], [F, R @ c @ star(R)]])


def local(rng, m, case, bob):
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

    # The change of basis at 10 requires the inverse of the entire
    # rotation at 01, including the unitary after the rotation.
    rot = [5, 6, 2, 1] if joint else [5, 2]
    put(W, rot, normal(rng, m * (2 if joint else 1), case))
    theta = W.copy().reshape(8 * m, 8 * m)
    if case == 1 and not joint:
        put(W, [1, 6], np.kron([[0, 1], [1, 0]], I))
    if case >= 2:
        for r in (4, 7) if joint else (3, 4):
            put(W, [r], randu(rng, m))
        L = np.kron([[0.8, -0.6], [0.6, 0.8]], I) if case == 2 else randu(rng, 2 * m)
        put(W, [2, 1] if joint else [1, 6], L)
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

    raw = star(U) @ post
    a = A.reshape(2, 8, m, 4 * m)
    end = post.reshape(2, 8, m, 4 * m)
    if joint:
        xmid = (theta @ pre).reshape(2, 8, m, 4 * m)
        zmid = (theta @ raw).reshape(2, 8, m, 4 * m)
        p = np.stack(
            [
                *X,
                *xmid[0, rot],
                *xmid[1, rot],
                a[1, 4],
                a[1, 7],
                a[0, 2],
                a[0, 1],
                a[1, 2],
                a[1, 1],
            ]
        )
        q = np.concatenate(
            (raw.reshape(2, 8, m, 4 * m), zmid[:, rot], end[:, [4, 7, 2, 1]]), axis=1
        )
    else:
        p = np.stack(
            [
                *X,
                a[0, 3],
                a[1, 4],
                a[0, 1],
                a[0, 6],
                a[1, 1],
                a[1, 6],
                a[0, 5],
                a[0, 2],
                a[1, 5],
                a[1, 2],
            ]
        )
        q = np.concatenate(
            (raw.reshape(2, 8, m, 4 * m), end[:, [3, 4, 1, 6, 5, 2]]), axis=1
        )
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


def split(tensor):
    k, u = tensor.shape[1:]
    return (
        tensor[: nx * nx].reshape(nx, nx, k, u),
        tensor[nx * nx :].reshape(2, 2, nz, nz, k, u),
    )


def subtract(tensor, R):
    """Evaluate the two weighted inequalities independently for each player."""
    k, u = tensor.shape[1:]
    X, Z = split(tensor)
    blank = np.zeros_like(X[2])

    def cost(a, M):
        return star(a.reshape(-1, u)) @ (M @ a.reshape(pk, -1)).reshape(-1, u)

    def pack(A, B, t):
        return np.concatenate([A, B, Z[:, :, t].reshape(4 * nz, k, u)])

    term = np.zeros((u, u), complex)
    for h in range(2 if joint else 1):
        pre0 = pack(X[2 + h], blank, 5 + h)
        pre1 = pack(blank, X[2 + h], 2 - h)
        if joint:
            post0 = pack(X[4 + h], X[8 + h], 8 + h)
            post1 = pack(X[6 + h], X[10 + h], 10 + h)
        else:
            post0 = pack(X[10], X[12], 12)
            post1 = pack(X[11], X[13], 13)
        term += eps**2 * (
            cost(pre1 + post1, R[:pk, :pk]) + cost(pre0 + post0, R[pk:, pk:])
        )
        term -= cost(pre0 - post0, R[:pk, :pk]) + cost(pre1 - post1, R[pk:, pk:])
    require(np.linalg.eigvalsh(term)[0] > -1e-10, "negative weighted difference")
    return term


def exchange(tensor):
    k, u = tensor.shape[1:]
    X, Z = split(tensor)
    return np.concatenate(
        (
            X.swapaxes(0, 1).reshape(-1, k, u),
            Z.transpose(1, 0, 3, 2, 4, 5).reshape(-1, k, u),
        )
    )


def exercise(rng, m, n, case, large, codes):
    H, weights = large[:size, :size], large[size:, size:]
    A, C, X, R = local(rng, m, case, False)
    B, D, Y, S = local(rng, n, case, True)
    k = m * n
    u = 16 * k
    T = mixed_rows(A, B, C, D, m, n).reshape(-1, 2 * u)
    O = endpoint_rows(m, n)
    E = star(O) @ T
    # Minimize over the two endpoint systems by dense linear solve.
    scalar = (s + 4) * np.eye(2 * u)
    expected = scalar - gram(T) - star(E) @ np.linalg.solve(scalar - gram(O), E)
    Z = np.zeros((size, k, 2 * u), complex)
    Z[: nx * nx, :, :u] = product_table(X, Y)
    for i, j in product(bits, repeat=2):
        start = nx * nx + (2 * i + j) * nz * nz
        Z[start : start + nz * nz, :, u:] = product_table(R[j], S[i])
    direct = Z.reshape(-1, 2 * u)
    got = star(direct) @ (H @ Z.reshape(size, -1)).reshape(-1, 2 * u)
    gap = gram(Z[codes])
    price = subtract(Z, weights) + subtract(exchange(Z), weights)
    residual = err(got + loss * gap + price - expected)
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
        _, zbad = split(bad)
        _, z0 = split(Z)
        zbad[0, 1], zbad[1, 0] = z0[1, 0], z0[0, 1]
        test = star(bad.reshape(-1, 2 * u)) @ (H @ bad.reshape(size, -1)).reshape(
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


def gauge_test(rng):
    """Check both changes of coordinates before the kernel calculation.

    Generate an original unitary with independent bases on its four
    ports. Include repeated angles, zeros and the allowed endpoint.
    """
    worst = 0.0
    for m in (1, 2, 3):
        d = m * (2 if joint else 1)
        e = np.eye(d)
        z = np.zeros_like(e)
        for variant in range(4):
            a = [
                np.full(d, eps),
                np.linspace(0, eps, d),
                rng.uniform(0, eps, d),
                np.zeros(d),
            ][variant]
            X, Y, H, G = [randu(rng, d) for _ in range(4)]
            c = np.diag((1 - a * a) / (1 + a * a))
            s0 = np.diag(2 * a / (1 + a * a))

            def block(A, B, z=z):
                return np.block([[A, z], [z, B]])

            W = block(X, Y) @ np.block([[c, -s0], [s0, c]]) @ block(H, G)
            if joint:
                r = star(H) @ star(X)
                U = X @ G @ r
                V = Y @ star(X) @ U
                gauged = W @ block(r, r)
                B = X
            else:
                U = star(H) @ G
                V = e
                gauged = block(star(H) @ star(X), star(G) @ star(Y)) @ W
                B = star(H)
            C, S = B @ c @ star(B), B @ s0 @ star(B)
            T = np.block([[C, -S @ U], [star(U) @ S, star(U) @ C @ U]])
            signed = block(e, -e) @ T
            worst = max(
                worst,
                err(gauged - block(e, V) @ T),
                err(star(signed) - signed),
                err(signed @ signed - np.eye(2 * d)),
            )
            diff = np.eye(2 * d) - T
            plus = np.eye(2 * d) + T
            for first, second in [
                (slice(0, d), slice(d, None)),
                (slice(d, None), slice(0, d)),
            ]:
                cost = eps**2 * gram(plus[second]) - gram(diff[first])
                require(np.linalg.eigvalsh(cost)[0] > -1e-11, "angle inequality")
    require(worst < 1e-11, "basis changes")
    return worst


def main():
    c, _ = implementation["load"]()
    H = np.zeros((size + 2 * pk, size + 2 * pk))
    for (i, j), entry in implementation["comparison"](c).items():
        a, b, d = map(float, entry.v)
        H[i, j] = a + t * (b + t * d)
    rng = np.random.default_rng(281227)
    codes = (
        [
            2,
            3,
            20,
            21,
            36,
            37,
            39,
            42,
            43,
            44,
            45,
            54,
            55,
            56,
            60,
            61,
            62,
            63,
            110,
            111,
            128,
            129,
            146,
            147,
            164,
            165,
        ]
        if joint
        else [2, 3, 16, 17, 28, 29, 31, 39, 40, 42, 43, 44, 48, 51, 87, 129, 156, 170]
    )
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
    print("Twelve changes of basis. Maximum residual", gauge_test(rng))


if __name__ == "__main__":
    main()
