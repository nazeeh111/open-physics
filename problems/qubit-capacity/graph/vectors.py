"""Compare the period formula with direct compressed Pauli matrices; check exact KL and list bounds."""

from collections import defaultdict

import numpy as np

if not __debug__:
    raise SystemExit("Run this checker with assertions enabled.")


def pauli(s):
    return sum(
        ((a in "XY") << i) + ((a in "ZY") << (i + len(s))) for i, a in enumerate(s)
    )


def span(rows):
    out = {0}
    for r in rows:
        out |= {x ^ r for x in out}
    return out


def rank_basis(elements):
    out = []
    found = {0}
    for x in sorted(elements):
        if x not in found:
            out.append(x)
            found |= {x ^ y for y in found}
    return out


def components(labels, moves):
    remain = set(labels)
    while remain:
        queue = [remain.pop()]
        for x in queue:
            for g in moves:
                if x ^ g in remain:
                    remain.remove(x ^ g)
                    queue.append(x ^ g)
        yield frozenset(queue)


def pauli_shift(q, X, n):
    """Apply X^a Z^b ignoring a single global phase."""
    d = 1 << n
    rel = [(-1) ** ((x & (q >> n)).bit_count()) for x in range(d)]
    return (np.array(rel)[:, None] * X)[np.arange(d) ^ (q & (d - 1))]


def pauli_basis(checks, n):
    d = 1 << n
    # Complete simultaneous eigenbasis constructed without graph phases.
    H = np.zeros((d, d), dtype=complex)
    for j, c in enumerate(checks):
        H += (
            (1 << j) * 1j ** ((c & (c >> n)).bit_count()) * pauli_shift(c, np.eye(d), n)
        )
    assert np.allclose(H, H.T.conj())
    eig, vec = np.linalg.eigh(H)
    assert np.allclose(eig[::-1], (d - 1) - 2 * np.arange(d))
    return vec[:, ::-1]


def run(name, checknames, accepted, k, expected=None):
    n = len(checknames)
    d = 1 << n
    E = range(d * d)

    def w(x):
        return ((x | (x >> n)) & (d - 1)).bit_count()

    def dot(x, y):
        return (((x & (y >> n)) ^ (y & (x >> n))).bit_count()) & 1

    def syndrome(x, B):
        return sum(dot(x, b) << j for j, b in enumerate(B))

    L0 = list(map(pauli, checknames))
    L = span(L0)
    assert len(L) == d and not any(dot(x, y) for x in L0 for y in L0)
    pi = [syndrome(e, L0) for e in E]
    first = {pi[e]: e for e in E}
    moves = [e for e in E if 0 < w(e) <= k]
    ball = [e for e in E if w(e) <= k // 2]
    comps = set(components(accepted, {pi[e] for e in moves}))
    phys = list(components((x for x in E if pi[x] in accepted), moves))
    basis = pauli_basis(L0, n)
    # Direct test: a generic Hermitian element of the compressed algebra has eigenvalue multiplicities m_j.
    rng = np.random.default_rng(574)

    def compressed_spectrum(sel):
        V = basis[:, sorted(sel)]
        generators = [V.conj().T @ pauli_shift(u, V, n) for u in moves]
        generators = [G for G in generators if np.linalg.norm(G) > 1.0e-8]
        D = np.zeros((len(sel), len(sel)), dtype=complex)
        if generators:
            for _ in range(15):
                A = sum(complex(*rng.normal(size=2)) * x for x in generators)
                D += A + A.conj().T
                D += A @ A.conj().T
        vals = np.linalg.eigvalsh(D)
        return list(
            np.diff(np.r_[0, 1 + np.where(np.diff(vals) > 1.0e-6)[0], len(vals)])
        )

    stats = set()
    allM = []
    visited = set()
    for G in phys:
        C = frozenset(pi[x] for x in G)
        if C in visited:
            continue
        visited.add(C)
        assert C in comps
        c = min(G)
        B = {c ^ x for x in G if all((y ^ c ^ x) in G for y in G)}
        H = B & L
        H0 = rank_basis(H)
        assert len(G) == len(C) * len(H)
        K = {x for x in B if syndrome(x, H0) == 0}
        U = []
        while True:
            u = next((x for x in K if any(dot(x, y) for y in K)), None)
            if u is None:
                break
            v = next(y for y in K if dot(u, y))
            U.extend([u, v])
            K = {x for x in K if not dot(x, u) and not dot(x, v)}
        A = U[::2]
        r = len(A)
        copies = {}
        for s, x in first.items():
            T = frozenset(y ^ s for y in C)
            if syndrome(x, H0) == 0 and T in comps:
                copies[T] = s
        z = len(copies)
        M = z << r
        allM.append(M)
        stats.add((z, r, len(H), len(K) // len(H), M))
        mults = compressed_spectrum(set().union(*copies))
        assert all(m == M for m in mults), (name, mults, M, stats)
        S = H0 + A
        logical = n - len(S)
        stab = span(S)
        assert len(stab) == 2 ** len(S) and all(syndrome(x, S) == 0 for x in S)
        sets = defaultdict(set)
        thick = {e ^ b for e in G for b in ball}
        for e in thick:
            s = syndrome(e, S)
            sets[s].add(min(e ^ x for x in stab))
        assert all(len(options) * M <= 1 << logical for options in sets.values()), (
            name,
            M,
            logical,
            max(map(len, sets.values())),
        )
        # Direct KL check using the proposed union code of dimension M.
        gauges = [x for x in L if syndrome(x, U) == 0]
        smallchecks = rank_basis(gauges) + A
        assert len(smallchecks) == n - r
        W = np.eye(d, dtype=complex)
        for c0 in smallchecks:
            W = 0.5 * (
                W + (1j ** ((c0 & (c0 >> n)).bit_count())) * pauli_shift(c0, W, n)
            )
        val, V = np.linalg.eigh(W)
        R = V[:, val > 0.5]
        assert R.shape[1] == 1 << r
        shifts = [
            next(t for t in E if pi[t] == s and syndrome(t, A) == 0)
            for s in copies.values()
        ]
        code = np.concatenate([pauli_shift(t, R, n) for t in shifts], axis=1)
        assert np.allclose(code.conj().T @ code, np.eye(M))
        pairs = {e ^ f for e in thick for f in thick}
        for diff in sorted(pairs):
            X = code.conj().T @ pauli_shift(diff, code, n)
            assert np.allclose(X, np.eye(M) * X[0, 0]), (name, M, diff)
    assert visited == comps
    if expected is not None:
        assert min(allM) == expected, (name, stats)
    print(
        name,
        "components",
        len(comps),
        "physical lifts",
        len(phys),
        "minimum",
        min(allM),
        "(copies,r,loop size,radical size,M)",
        stats,
    )


if __name__ == "__main__":
    run(
        "both sources",
        ["XXXXI", "ZZZZI", "XXIIX", "ZIZIZ", "ZZIII"],
        range(0, 32, 4),
        1,
        expected=4,
    )
    run(
        "pure internal",
        ["XXXXI", "ZZZZI", "XXIIX", "ZIZIZ", "ZZIII"],
        range(0, 16, 4),
        1,
        expected=2,
    )
    run(
        "loops forbid copies",
        ["XXXXI", "ZZZZI", "XXIIX", "ZIZIZ", "ZZIII"],
        range(32),
        1,
        expected=1,
    )
    run(
        "nonlinear external + internal",
        ["XXXXXXI", "ZZZZZZI", "XXIIIIX", "ZIZIIIZ", "ZZIIIII", "IIIZZII", "IIIIZZI"],
        range(0, 48, 4),
        1,
        expected=6,
    )
    run(
        "radius one exact correction",
        ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ", "ZZZZZ"],
        [0, 16],
        2,
        expected=2,
    )
    run(
        "mixed components",
        ["XXXXI", "ZZZZI", "XXIIX", "ZIZIZ", "ZZIII"],
        [0, 4, 8, 12, 16, 20],
        1,
        expected=1,
    )
    # Random graph-state diagonal sets with nonuniform components.
    for seed in range(6):
        rng = np.random.default_rng(374 + seed)
        g = np.triu(rng.integers(2, size=(5, 5)), 1)
        g += g.T
        names = [
            "".join("X" if i == j else "Z" if g[i, j] else "I" for j in range(5))
            for i in range(5)
        ]
        sub = rng.choice(32, size=seed + 4, replace=False)
        run("random " + str(seed), names, set(map(int, sub)), 1)

    print("All 12 compressed-matrix, logical-list and correction tests passed.")
