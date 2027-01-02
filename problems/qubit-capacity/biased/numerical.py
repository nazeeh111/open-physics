"""Physical and matrix checks. Run with python3.13 -B numerical.py."""

import itertools
import math

import numpy as np

if not __debug__:
    raise RuntimeError("The numerical checker needs Python assertions.")

d0 = 2 / 69
r0 = 22445 / 26128
rng = np.random.default_rng(275812)


def normc(a):
    return a / a.trace().real


def entropy(p):
    p = p[p > 0]
    return -p @ np.log(p)


def S(a):
    return entropy(np.linalg.eigvalsh(a))


def metric(a, x):
    e, u = np.linalg.eigh(a)
    e1 = e[:, None]
    k = np.divide(
        np.log(e1) - np.log(e),
        e1 - e,
        out=np.broadcast_to(1 / e, a.shape).copy(),
        where=e1 != e,
    )
    return np.sum(k * abs(u.conj().T @ x @ u) ** 2)


def draw(d, k=None):
    if k is None:
        k = d
    z = rng.normal(size=(d, k, 2)) @ [1, 1j]
    return normc(z @ z.conj().T)


def J(a, b, A, B):
    return (a + b) * S((a * A + b * B) / (a + b)) - a * S(A) - b * S(B)


def random_test():
    small = math.inf
    for _ in range(256):
        dim = rng.integers(2, 8)
        A, B = draw(dim), draw(dim)
        a, b = 10 ** rng.uniform(-8, 0, size=2)
        D = draw(dim) - draw(dim)
        D *= float(d0) / max(abs(np.linalg.eigvalsh(D)))
        e, U = np.linalg.eigh(A)
        h = (U * e**0.5) @ U.conj().T
        L = h @ D @ h
        L = (L - L.trace().real * A) / 2
        s = rng.uniform()
        T = (1 - s) * A + s * B
        assert (
            metric(T, L) ** 0.5
            <= metric(A, L) ** 0.5 + float(d0) * s * metric(T, B - A) ** 0.5 + 1e-11
        )
        assert J(a, b, A + L, B) + 1e-13 >= float(r0) * J(a, b, A, B) - 8 * a * metric(
            A, L
        )
        v = rng.uniform()
        assert J(a * v, b * (1 - v), A, B) + J(
            a * (1 - v), b * v, A, B
        ) + 1e-13 >= 4 * v * (1 - v) * J(a, b, A, B)
    for case in range(512):
        dim = rng.integers(2, 8)
        q = rng.choice([0.0001, 0.00005, 1e-6])
        b = rng.choice([-1, 1]) * math.sqrt(2 * q)
        c = rng.choice([-1, 1, rng.uniform(-1, 1)]) * q
        a, d = 16 / 5, 25 / 8
        if case % 2:
            q = 1 / 11_000_000
            b = 1 / 2000
            c = q * 24 / 25
            a, d = 19 / 5, 151 / 40
        noise = np.array([1 - q + b, q + c, 1 - q - b, q - c]) / 2
        probs = rng.dirichlet(4 * [rng.choice([0.05, 1.0])])
        states = np.stack([draw(dim, rng.integers(1, dim + 1)) for _ in range(4)])
        if rng.random() < 0.3:
            states[2:] = states[:2]
        A = probs[:, None, None] * states

        def avg(a):
            return sum(
                m.trace().real * S(normc(m)) for m in a if m.trace().real > 1e-300
            )

        M = S(A.sum(axis=0))
        IX = M - avg(A[:2] + A[2:])
        IZ = M - avg(A) - IX
        Y = np.array(
            [np.einsum("i,ijk->jk", noise[np.arange(4) ^ j], A) for j in range(4)]
        )
        IY = M - avg(Y)
        assert (1 - a * q) * IX + d * q * IZ - IY >= -5e-13
        if IX > 1e-3:
            small = min(small, (IX + d * q * IZ - IY) / (q * IX))
    print(
        "256 noncommuting curvature checks and 512 quantum-message tests passed.",
        "Smallest observed first-bit loss coefficient",
        round(small, 6),
    )


I, X, Z = np.eye(2), np.array([[0.0, 1.0], [1.0, 0]]), np.diag([1.0, -1.0])
mat = [I, X, Z, X @ Z]


def kron(xs):
    A = np.ones((1, 1))
    for x in xs:
        A = np.kron(A, x)
    return A


def random_clifford(n):
    W = np.eye(2**n, dtype=complex)
    i = np.arange(2**n)
    for j in range(4 * n):
        a = rng.integers(n)
        gate = [(X + Z) / math.sqrt(2), np.diag([1, 1j])][j % 2]
        W = kron(gate if z == a else I for z in range(n)) @ W
        if n > 1:
            b = (a + 1 + rng.integers(n - 1)) % n
            W = W[i ^ (((i >> a) & 1) << b)]
    return W


def cqI(ens, keys):
    # Subnormalized quantum states, grouped by classical observations.
    d = {}
    for key, state in zip(keys, ens):
        d[key] = d.get(key, 0) + state
    return S(sum(d.values())) - sum(
        x.trace().real * S(normc(x)) for x in d.values() if x.trace().real > 1e-15
    )


def frame(n, trial):
    dim = 2**n
    W = random_clifford(n)
    pi = rng.dirichlet(np.ones(dim) * 0.3)
    if trial % 3 == 1:
        pi[rng.random(dim) < 0.3] = 0.0
        if pi.sum() == 0:
            pi[-1] = 1.0
        pi /= pi.sum()
    if trial % 3 == 2:
        pi = np.full(dim, 1 / dim)
    rho = (W * pi) @ W.conj().T
    Y = np.zeros((dim, dim), complex)
    U = np.zeros((dim**2, dim**2), complex)
    labels = list(itertools.product(range(4), repeat=n))
    probs = []
    st = []
    invert = {}
    index = np.arange(dim)
    signs = np.array([[(-1) ** ((i & j).bit_count()) for j in index] for i in index])
    phi = signs * np.sqrt(pi)
    noises = []
    for i in range(n):
        q = rng.choice([0.0001, 0.00005])
        b = rng.choice([-1, 1]) * math.sqrt(2 * q)
        c = q * rng.choice([-1, 1, rng.uniform(-1, 1)])
        if trial in (4, 5):
            q = 1 / 11_000_000
            b = 1 / 2000
            c = q * 24 / 25
        noises.append(np.array([1 - q + b, q + c, 1 - q - b, q - c]) / 2)
    for e in labels:
        m = kron(mat[i] for i in e)
        mass = math.prod(noise[j] for noise, j in zip(noises, e))
        probs.append(mass)
        Y += mass * m @ rho @ m.conj().T
        v = (m @ (W * np.sqrt(pi))).reshape(-1)
        U += mass * np.outer(v, v.conj())
        B = W.conj().T @ m @ W
        s = int(np.argmax(abs(B[:, 0])))
        d = B[index ^ s, index] / B[s, 0]
        t = int(np.argmax(abs(signs @ d)))
        assert np.max(abs(d - signs[t])) < 1e-10
        invert[s, t] = e
        st.append((s, t))
    Ic = S(Y) - S(U)
    # Compute both observed ensembles directly, without using the entropy identity.
    bare = np.zeros((dim**2, dim, dim))
    dual = np.zeros_like(bare)
    for p, (s, t) in zip(probs, st):
        if p == 0:
            continue
        for v in range(dim):
            bare[(index ^ s) * dim + v, index, index] += p * pi / dim
            dual[s * dim + (v ^ t)] += p / dim * np.outer(phi[v], phi[v])
    bvals = np.arange(dim**2)
    I1 = cqI(bare, bvals)
    I2 = cqI(dual, bvals)
    assert abs(Ic - (I1 + I2 - entropy(pi))) < 2e-11
    assert Ic <= 1e-12
    # Every complementary pair of full, one-bit or empty observations.
    bstates = [np.diag(pi[i] * np.eye(dim)[i] / dim) for i in index for j in index]
    dstates = [np.outer(phi[j], phi[j]) / dim for j in index]

    def keys(s, t, F):
        return tuple(m & j for j, m in zip(invert[s, t], F))

    bad = False
    for F in itertools.product([0, 1, 3], repeat=n):
        Fc = tuple({0: 3, 1: 1, 3: 0}[j] for j in F)
        J1 = cqI(bstates, [keys(i, j, F) for i in index for j in index])
        J2 = cqI(dstates, [keys(0, j, Fc) for j in index])
        assert abs(J1 + J2 - entropy(pi)) < 1e-11
        if F == (0,) * n and entropy(pi) > 0.01:
            wrong = cqI(dstates, [keys(0, j, F) for j in index])
            assert abs(J1 + wrong - entropy(pi)) > 0.009
            bad = True
    assert bad or entropy(pi) <= 0.01
    return Ic


def fixed_cycle():
    """Six Pauli translates on a five-cycle, a nonlinear message set."""

    # The shift and phase in the graph basis are z+Adj x and x.
    def rot(x):
        return ((x << 1) | (x >> 4)) & 31

    words = [0]
    word = 0b11010
    for _ in range(5):
        words.append(word)
        word = rot(word)
    assert len(set(words)) == 6
    words = np.array(words)
    forbidden = set()
    for i in range(5):
        x = 1 << i
        z = rot(x) ^ (x >> 1 | ((x & 1) << 4))
        forbidden.update([x, z, x ^ z])
    assert not set((words[:, None] ^ words).ravel()).intersection(forbidden)
    print("Five-cycle two-experiment check, in bits:")
    for p in ([20199, 2, 19799, 0], [275137475, 49, 274862475, 1]):
        # Internal label order I, X, Z, XZ.
        prob = np.array(p) / sum(p)
        shifts = np.zeros(32)
        sigmas = np.zeros((32, 6, 6))
        for lab in itertools.product(range(4), repeat=5):
            x = sum((j & 1) << i for i, j in enumerate(lab))
            z = sum((j >> 1) << i for i, j in enumerate(lab))
            s = z ^ rot(x) ^ (x >> 1 | ((x & 1) << 4))
            t = x
            mass = math.prod(prob[j] for j in lab)
            shifts[s] += mass
            phase = np.array([(-1) ** ((i & t).bit_count()) for i in words])
            sigmas[s] += mass * np.outer(phase, phase) / 6
        y = sum(shifts[np.arange(32) ^ i] for i in words) / 6
        I1 = (entropy(y) - entropy(shifts)) / math.log(2)
        I2 = math.log2(6) + (entropy(shifts) - sum(map(S, sigmas))) / math.log(2)
        Ic = I1 + I2 - math.log2(6)
        assert Ic < 0 and abs(Ic - physical_cycle(prob, words)) < 2e-11
        print(f"  {I1:.10g} + {I2:.12g} - log2(6) = {Ic:.10g}")


def side_test():
    """Reconstruct the three conditional informations directly."""

    def outer(v):
        return np.outer(v, v.conj())

    def H(x):
        return entropy(np.array([x, 1 - x]))

    for probs in (
        [20199, 19799, 2, 0],
        [275137475, 274862475, 49, 1],
        [27, 11, 8, 4],
        [5, 2, 0, 1],
        [4, 3, 2, 1],
        [1, 1, 1, 1],
    ):
        # Use order I, Z, X, XZ for these matrices.
        p = np.array(probs) / sum(probs)
        D = np.diag(np.sqrt(p))
        base = np.array(
            [[1, 0, 0.5, 0.5], [0, 1, 0.5, 0.5], [0.5, 0.5, 1, 0], [0.5, 0.5, 0, 1]]
        )
        G = D @ base @ D
        w = D @ np.array([1, 1, -1, -1])
        eig, U = np.linalg.eigh(G)
        overlap = abs(U.T @ w) ** 2
        R = 0 if min(p) == 0 else 16 / sum(1 / p)
        nonzero = eig > 1e-12
        assert abs(R - overlap[~nonzero].sum()) < 2e-10
        for r in (0.0125, 0.1, 0.25, 0.41):
            t = np.zeros((2, 4, 4, 4))
            for m, x, z in itertools.product((0, 1), repeat=3):
                v = np.zeros(4)
                v[0] = math.sqrt((1 - r) / 2)
                v[1 + x] = (-1) ** z * v[0]
                v[3] = (-1) ** (x + m) * math.sqrt(r)
                t[m, x * 2 + z] = outer(v)

            def information(states):
                return np.mean(
                    [
                        S(A) - 0.5 * (S(B) + S(C))
                        for A, B, C in zip(states.mean(axis=0), *states)
                    ]
                )

            assert abs(information(t) - H(r)) < 1e-12
            assert (
                abs(
                    information(t.reshape(2, 2, 2, 4, 4).mean(axis=2))
                    - (1 + r) / 2 * H(2 * r / (1 + r))
                )
                < 1e-12
            )
            post = sum(p[j] * t[:, np.arange(4) ^ j] for j in range(4))
            observed = information(post)
            gram = H(r) + (1 - r) * S(G) - S((1 - r) * G + r * outer(w))
            lower = H(r) - H(r * R) + r * (np.log(eig[nonzero]) @ overlap[nonzero])
            assert abs(observed - gram) < 1e-11 and observed >= lower - 1e-11
    print("24 quantum conditioning and Gram comparisons passed.")


def physical_cycle(prob, words):
    """Direct Pauli evolution of the five-cycle projector and its purification."""

    def edge_count(s):
        return sum(((s >> j) & 1) * ((s >> ((j + 1) % 5)) & 1) for j in range(5))

    graph = np.array(
        [
            [(-1) ** (edge_count(s) + int(s & word).bit_count()) for word in words]
            for s in range(32)
        ]
    ) / math.sqrt(32)
    assert np.max(abs(graph.T @ graph - np.eye(6))) < 1e-12
    weighted = []
    for e in itertools.product(range(4), repeat=5):
        mass = math.prod(prob[j] for j in e)
        if not mass:
            continue
        weighted.append((math.sqrt(mass / 6) * kron(mat[j] for j in e) @ graph).ravel())
    weighted = np.array(weighted)
    joint = weighted.T @ weighted
    receiver = np.trace(joint.reshape(32, 6, 32, 6), axis1=1, axis2=3)
    return (S(receiver) - S(joint)) / math.log(2)


def branch_tests():
    """Five physical input qubits A W P, and a one-qubit reference M."""
    U = np.eye(4)[[0, 2, 1, 3]]
    U[3, 3] = -1
    U = np.kron(U, X)
    V = np.kron(np.diag([1, -1, -1, 1]), Z)
    plus = np.eye(8)[:, np.diag(V) > 0]
    change = np.hstack((plus, U @ plus))
    assert np.array_equal(change.T @ U @ change, np.kron(X, np.eye(4)))
    assert np.array_equal(change.T @ V @ change, np.kron(Z, np.eye(4)))

    def side(x, z, m):
        r = 0.17
        w = np.zeros(4)
        w[0] = math.sqrt((1 - r) / 2)
        w[1 + x] = (-1) ** z * w[0]
        w[3] = (-1) ** (x + m) * math.sqrt(r)
        return w

    def branch(pure, transform):
        """Average over the hidden P labels and undo a reported W label."""
        gate = np.kron(np.eye(2), transform)
        known = np.kron(np.eye(4), np.kron(X, X @ Z))
        vectors = []
        for i, j in itertools.product(mat, repeat=2):
            # Reshaped coefficient matrix, rows MAW and columns P.
            a = known @ gate @ pure @ np.kron(i, j).T
            vectors.append((known.T @ a).ravel() / 4)
        a = np.stack(vectors)
        return a.T @ a

    phi = np.eye(2).ravel() / math.sqrt(2)
    for seed in ("phase", "Bell"):
        pure = np.zeros((16, 4))
        h = 0.08
        for m, j in itertools.product(range(2), repeat=2):
            if seed == "phase":
                v = change.T @ np.kron(side(0, 0, m), I[j]) / 2
            else:
                v = (
                    np.kron(np.kron([I, Z][j], I) @ phi, I[0])
                    * math.sqrt(1 + (-1) ** (j + m) * h)
                    / 2
                )
            pure[:, 2 * m + j] = np.kron(I[m], v)
        assert (
            np.linalg.matrix_rank(pure) == 4 and abs(np.linalg.norm(pure) - 1) < 1e-12
        )
        for x, z in itertools.product(range(2), repeat=2):
            actual = branch(pure, np.kron(mat[x + 2 * z], np.eye(4)))
            expected = np.zeros((16, 16))
            for m in range(2):
                M = np.outer(I[m], I[m]) / 2
                if seed == "phase":
                    v = side(x, z, m)
                    rho = change.T @ np.kron(np.outer(v, v), I / 2) @ change
                else:
                    rho = np.zeros((8, 8))
                    for j in range(2):
                        v = np.kron(np.kron(mat[x + 2 * (z ^ j)], I) @ phi, I[0])
                        rho += (1 + (-1) ** (m + j) * h) / 2 * np.outer(v, v)
                expected += np.kron(M, rho)
            assert np.max(abs(actual - np.kron(expected, np.eye(4) / 4))) < 1e-12
    print("Eight five-qubit Pauli branches verified on two rank-four seeds.")


def general_inputs():
    """Arbitrary isometric subspaces, including non-stabilizer projections."""

    def coherence(rho):
        return entropy(np.diag(rho).real) - S(rho)

    for d in (2, 3, 4):
        for probs in ([20199, 2, 19799, 0], [275137475, 49, 274862475, 1]):
            p = np.array(probs) / sum(probs)
            eps = (3 / 40 / 20000 if probs[-1] == 0 else 1 / 40 / 11000000) ** 3
            for _ in range(3):
                code = np.linalg.qr(rng.normal(size=(8, d, 2)) @ [1, 1j])[0]
                basis = random_clifford(3)
                joint = np.zeros((8 * d, 8 * d), complex)
                score = 0.0
                for e in itertools.product(range(4), repeat=3):
                    weight = math.prod(p[j] for j in e)
                    images = kron(mat[j] for j in e) @ code
                    v = images.ravel() / math.sqrt(d)
                    joint += weight * np.outer(v, v.conj())
                    # Decoder inverts the encoder on the code and replaces
                    # the orthogonal complement by the first logical letter.
                    A = code.conj().T @ images
                    score += (
                        weight
                        * (abs(np.trace(A)) ** 2 + 1 - np.linalg.norm(A[:, 0]) ** 2)
                        / d**2
                    )
                receiver = np.trace(joint.reshape(8, d, 8, d), axis1=1, axis2=3)
                Ic = S(receiver) - S(joint)
                q = coherence(basis.conj().T @ receiver @ basis)
                H = entropy(
                    np.diag(basis.conj().T @ code @ code.conj().T @ basis / d).real
                )
                assert Ic <= (1 - eps) * H - math.log(d) - q + 1e-12
                error = 1 - score
                fano = entropy(np.array([error, score])) + error * math.log(d * d - 1)
                assert 2 * math.log(d) - fano + q <= (1 - eps) * H + 1e-12
    print("18 arbitrary encoder and measurement-entropy tests passed.")


if __name__ == "__main__":
    random_test()
    scores = [frame(n, t) for n in range(1, 5) for t in range(6)]
    print(
        "24 physical Clifford experiments and all 720 complementary reveal pairs passed."
    )
    print("Coherent information in nats, min and max:", min(scores), max(scores))
    fixed_cycle()
    side_test()
    branch_tests()
    general_inputs()
    print("All numerical checks passed.")
