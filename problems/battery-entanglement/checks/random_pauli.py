"""Independent finite checks of the Pauli lemmas. Python 3 + NumPy only.

Run with python3 -B random_pauli.py. No data files or original test code are used.
The uniform sample includes the identity and permits repeated words.
"""

from collections import Counter
from functools import reduce
from itertools import combinations_with_replacement, product
from math import factorial, perm, prod, sqrt

import numpy as np

I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]], complex)
Z = np.diag([1, -1]).astype(complex)
ALPHABET = dict(zip("IXYZ", (I, X, Y, Z)))


def require(value, detail):
    if not value:
        raise ArithmeticError(detail)


def kron(words):
    return reduce(np.kron, words)


def pauli(word):
    return kron([ALPHABET[k] for k in word])


def all_words(r):
    return np.array([pauli(w) for w in product("IXYZ", repeat=r)])


def physical_signs(words):
    """Determine each sign from actual matrix products, including Y."""
    pairs = words[:, None] @ words[None, :]
    squares = pairs @ pairs
    table = squares[:, :, 0, 0].real.astype(np.int64)
    require(np.all(abs(table) == 1), "np.all(abs(table) == 1)")
    require(
        np.array_equal(squares, table[:, :, None, None] * np.eye(words.shape[-1])),
        "np.array_equal(squares, table[:, :, None, None] * np.eye(words.shape[-1]))",
    )
    return table


def test_entry_moments():
    # The swap formula tests every joint entry product, including unconjugated
    # off-diagonal products. For a Hermitian word conjugation swaps entry indices.
    for r in range(1, 5):
        d = 1 << r
        words = all_words(r)
        sample_sum = np.einsum("nij,nkl->ikjl", words, words).reshape(d * d, d * d)
        swap = (
            np.eye(d * d)
            .reshape(d, d, d, d)
            .transpose(1, 0, 2, 3)
            .reshape(d * d, d * d)
        )
        require(
            np.array_equal(sample_sum, d * swap), "np.array_equal(sample_sum, d * swap)"
        )
        u = np.arange(d) + 1j * (np.arange(d) ** 2 + 1)
        coeffs = u.conj() @ words @ u
        require(
            np.sum(coeffs**2) == d * np.vdot(u, u) ** 2,
            "np.sum(coeffs ** 2) == d * np.vdot(u, u) ** 2",
        )
        require(
            np.array_equal(words @ words, np.broadcast_to(np.eye(d), words.shape)),
            "np.array_equal(words @ words, np.broadcast_to(np.eye(d), words.shape))",
        )
    print("Entry covariance and Parseval, exact at dimensions 2,4,8,16")


def gaussian_comparison():
    # Five univariate Gaussian quadrature nodes integrate degree <=9.
    # Compare all ordered length-eight matrix words, rather than assuming
    # that exchanged factors commute with the other summands.
    words = all_words(1)
    nodes, weights = np.polynomial.hermite_e.hermegauss(5)
    assignments = np.array(list(product(range(5), repeat=4)))
    g = np.einsum("ab,bij->aij", nodes[assignments], words) / 2
    weights = weights[assignments].prod(axis=1)
    weights /= sum(weights)
    x = np.concatenate((words, -words))
    other = (2 * X + Y - Z + 0.5 * I) / 3

    def word_mean(mask, factors, probabilities):
        out = np.broadcast_to(np.eye(2), factors.shape)
        for j in range(8):
            out = out @ (factors if mask & (1 << j) else other)
        return np.average(np.trace(out, axis1=-2, axis2=-1) / 2, weights=probabilities)

    diffs = []
    for mask in range(256):
        delta = word_mean(mask, g, weights) - word_mean(mask, x, None)
        if mask.bit_count() <= 2:
            require(abs(delta) < 1e-12, "abs(delta) < 1e-12")
        diffs.append(delta)
    require(abs(diffs[-1]) > 0.1, "abs(diffs[-1]) > 0.1")

    def polynomial(factors, probabilities):
        z = np.linalg.matrix_power(other + factors, 8)
        return np.average(np.trace(z, axis1=-2, axis2=-1) / 2, weights=probabilities)

    require(
        abs(sum(diffs) - polynomial(g, weights) + polynomial(x, None)) < 1e-10,
        "abs(sum(diffs) - polynomial(g, weights) + polynomial(x, None)) < 1e-10",
    )
    print("Gaussian quadrature matches all 37 words of exchange degree at most two")


def signed_and_trace():
    """All ordered draws, grouped by permutations since both norms are invariant."""
    m = 4
    words = all_words(2)
    draws = np.array(list(combinations_with_replacement(range(m * m), m)))
    multiplicity = np.array(
        [
            factorial(m) // prod(factorial(n) for n in Counter(row).values())
            for row in draws
        ]
    )
    require(sum(multiplicity) == (m * m) ** m, "sum(multiplicity) == (m*m)**m")
    signs = np.array(list(product([1, -1], repeat=m)))
    operators = np.einsum("si,bijt->bsjt", signs, words[draws])
    eig, vec = np.linalg.eigh(operators)
    radii = np.max(abs(eig), axis=-1)
    maxima = np.max(radii, axis=1)
    choices = np.argmax(radii, axis=1)
    rows = np.arange(len(draws))
    vectors = vec[rows, choices]
    idx = np.argmax(abs(eig[rows, choices]), axis=-1)
    extremals = vectors[rows, :, idx]
    expectations = np.einsum(
        "bj,bijt,bt->bi", extremals.conj(), words[draws], extremals
    )
    require(
        np.max(abs(np.sum(abs(expectations), axis=1) - maxima)) < 1e-12,
        "np.max(abs(np.sum(abs(expectations), axis=1) - maxima)) < 1e-12",
    )
    table = physical_signs(words)
    matrices = table[draws[:, :, None], draws[:, None, :]]
    cnorm = np.max(abs(np.linalg.eigvalsh(matrices)), axis=-1)
    es = np.average(maxima, weights=multiplicity)
    er = np.average(radii.mean(axis=1), weights=multiplicity)
    ec = np.average(cnorm, weights=multiplicity)
    require(es <= sqrt(m) + 2 * er, "es <= sqrt(m) + 2 * er")
    require(np.min(maxima) >= sqrt(m) - 1e-12, "np.min(maxima) >= sqrt(m) - 1e-12")
    require(np.min(maxima + cnorm) <= es + ec, "np.min(maxima + cnorm) <= es + ec")
    # A finite, nonsymmetric set of test directions also exercises the
    # one-sided (not absolute outside the supremum) contraction step.
    rng = np.random.default_rng(93728)
    directions = rng.normal(size=(23, m)) + 1j * rng.normal(size=(23, m))
    directions /= np.linalg.norm(directions, axis=1, keepdims=True)
    f = np.einsum("an,bnm,am->ba", directions.conj(), words, directions).real
    observed = f[draws]

    def signed(a):
        return np.einsum("si,bin->bsn", signs, a).max(axis=-1).mean(axis=-1)

    require(
        np.max(signed(abs(observed)) - signed(observed)) < 1e-12,
        "np.max(signed(abs(observed)) - signed(observed)) < 1e-12",
    )
    sup_abs = abs(observed).sum(axis=1).max(axis=1)
    require(
        np.average(sup_abs - 2 * signed(abs(observed)), weights=multiplicity)
        <= sqrt(m),
        "np.average(sup_abs - 2*signed(abs(observed)), weights=multiplicity) <= sqrt(m)",
    )
    traces = {}
    for ell in (2, 3, 4, 5):
        vals = np.trace(np.linalg.matrix_power(matrices, 2 * ell), axis1=1, axis2=2)
        traces[ell] = int(multiplicity @ vals)
    # Independent fair off-diagonals give a different fourth trace moment.
    rows, cols = np.triu_indices(m, k=1)
    edges = np.array(list(product([1, -1], repeat=len(rows))))
    w = np.broadcast_to(np.eye(m, dtype=np.int64), (len(edges), m, m)).copy()
    w[:, rows, cols] = w[:, cols, rows] = edges
    require(
        np.trace(np.linalg.matrix_power(w, 4), axis1=1, axis2=2).sum()
        == len(edges) * 136,
        "np.trace(np.linalg.matrix_power(w, 4), axis1=1, axis2=2).sum() == len(edges)*136",
    )
    require(traces[2] == 287 * (m * m) ** m // 2, "traces[2] == 287 * (m*m)**m // 2")
    print(
        f"{len(draws)} permutation classes covering {sum(multiplicity)} ordered draws at m=d=4"
    )
    print(
        f"E max signed norm {es:.12f}, E random-signed norm {er:.12f}, E commutation norm {ec:.12f}"
    )
    print(f"Trace numerators with denominator {sum(multiplicity)} = {traces}")
    return traces


def patterns(n, prefix=(0,), next_new=1):
    if len(prefix) == n:
        yield prefix
    else:
        for k in range(next_new + 1):
            yield from patterns(n, prefix + (k,), max(next_new, k + 1))


def odd_edge_rank(walk, v):
    # Toggle edges of the walk, independently of its incidence matrix.
    rows = [0] * v
    for u, w in zip(walk, walk[1:] + walk[:1]):
        rows[u] ^= 1 << w
        rows[w] ^= 1 << u
    pivots = {}
    for row in rows:
        while row:
            lead = row.bit_length()
            if lead in pivots:
                row ^= pivots[lead]
            else:
                pivots[lead] = row
                break
    return len(pivots)


def compare_patterns(traces):
    table = physical_signs(all_words(1))
    tuples = {
        v: np.indices((4,) * v, dtype=np.int8).reshape(v, -1) for v in range(1, 9)
    }
    count = 0
    explicit = 0
    for ell in (2, 3, 4, 5):
        histogram = Counter()
        for walk in patterns(2 * ell):
            v = 1 + max(walk)
            rank = odd_edge_rank(walk, v)
            require(
                rank >= 2 * v - 2 * ell - 2 and rank % 2 == 0,
                "rank >= 2*v - 2*ell - 2 and rank % 2 == 0",
            )
            histogram[v, rank] += 1
            count += 1
            if ell <= 4:
                # Directly multiply physical signs over every assignment, including
                # coincident labels on distinct positions and arbitrary self-loops.
                assignments = tuples[v]
                values = np.ones(4**v, dtype=np.int8)
                for a, b in zip(walk, walk[1:] + walk[:1]):
                    values *= table[assignments[a], assignments[b]].astype(np.int8)
                require(
                    int(np.sum(values)) * (1 << rank) == 4**v,
                    "int(np.sum(values)) * (1 << rank) == 4**v",
                )
                explicit += 1
        direct = sum(
            n * perm(4, v) * 4 ** (8 - rk) for (v, rk), n in histogram.items() if v <= 4
        )
        require(direct == traces[ell], "direct == traces[ell]")
        p = 4 * ell
        h = 1 << p
        for m, d in [
            (1 << (8 * ell), 1 << (8 * ell)),
            ((1 << (8 * ell + 2)) + 1, 1 << (8 * ell + 3)),
            ((1 << (8 * ell + 8)) - 1, 1 << (8 * ell + 8)),
        ]:
            for v, rk in histogram:
                lhs = perm(m, v) * p ** (ell + 1) * h**rk
                rhs = 4**ell * perm(p, v) * m ** (ell + 1) * d**rk
                require(lhs <= rhs, "lhs <= rhs")
    print(
        f"{count} equality patterns through length 10 checked, {explicit} directly enumerated through length 8"
    )
    print("Rank, falling-factorial ratio, and physical trace sums agree exactly")


def test_coupling():
    # p=3 suffices to exhaust the coupling law. The manuscript uses p>=8
    # for large-m bounds only. Use the exact tensor-product signs here.
    table = physical_signs(all_words(3))
    plus = (table == 1).tolist()
    profiles = Counter()
    for a, b, c in product(range(64), repeat=3):
        ma = int(a == 0)
        mb = int(b in (0, a))
        mc = int(c in (0, a, b, a ^ b))
        # Bits ordered (a,b), (a,c), (b,c). Only prior marks may decide the mask.
        keep = 3 * (1 - ma) + 4 * (1 - mb)
        after = keep & ((1 - mb) + 6 * (1 - mc))
        original = plus[a][b] + 2 * plus[a][c] + 4 * plus[b][c]
        profiles[keep, after, original, ma + mb + mc] += 1
    counts = [0] * 8
    too_late = [0] * 8
    for (mask, after, raw, n), multiplicity in profiles.items():
        for fresh in range(8):
            code = (mask & raw) | (~mask & fresh)
            counts[code] += multiplicity
            too_late[(after & raw) | (~after & fresh)] += multiplicity
            require(
                8 * (raw ^ code).bit_count() <= 8 * 3 * n,
                "8*(raw ^ code).bit_count() <= 8*3*n",
            )
    require(counts == [64**3] * 8, "counts == [64**3]*8")
    require(len(set(too_late)) > 1, "len(set(too_late)) > 1")
    require(
        sum(too_late[1::2]) * 4096 == sum(too_late) * 1985,
        "sum(too_late[1::2])*4096 == sum(too_late)*1985",
    )
    print("Eight coupled sign outputs occur exactly 262144 times apiece")
    print(
        "Filling also on the new mark instead gives biased first-edge probability 1985/4096"
    )
    for p in range(8, 65, 4):
        counts = [1]
        total = 1 << (2 * p)
        for k in range(p):
            nxt = [0] * (k + 2)
            for j, n in enumerate(counts):
                marked = 1 << (k - j)
                nxt[j + 1] += n * marked
                nxt[j] += n * (total - marked)
            counts = nxt
        require(sum(counts) == total**p, "sum(counts) == total**p")
        ell = p // 4
        require(
            sum(j**ell * n for j, n in enumerate(counts)) * p**ell
            <= factorial(ell) * 4**ell * total**p,
            "sum(j**ell * n for j,n in enumerate(counts)) * p**ell <= factorial(ell)*4**ell*total**p",
        )
        for j in range(1, p + 1):
            require(
                sum(counts[j:]) * (1 << (p * j)) <= p**j * total**p,
                "sum(counts[j:]) * (1 << (p*j)) <= p**j * total**p",
            )
    print("Exact mark-count recursion passes at p = 8,12,...,64")


def physical_test(names):
    # Both test cases have exactly two anticommuting pairs, enough to host
    # an entire 4-dimensional logical register. At least one Y is essential.
    R = np.array([pauli(name) for name in names])
    m = len(names)
    chi = physical_signs(R)
    physical = [list("I" * m) for _ in range(m)]
    for i in range(m):
        physical[i][i] = "Z"
        for j in range(i + 1, m):
            if chi[i, j] == -1:
                for row in physical:
                    row.append("I")
                physical[i][-1] = "X"
                physical[j][-1] = "Z"
    P = np.array([pauli(w) for w in physical])
    require(
        np.array_equal(physical_signs(P), chi), "np.array_equal(physical_signs(P), chi)"
    )
    d = P.shape[-1]
    require(d == 64, "d == 64")
    start = np.kron(np.ones((2**m, 1)) / sqrt(2**m), np.eye(m))
    embedding = np.zeros_like(start, dtype=complex)
    for bits in product([0, 1], repeat=m):
        prod_p = np.eye(d)
        prod_r = np.eye(m)
        for i, bit in enumerate(bits):
            if bit:
                prod_p = prod_p @ P[i]
                prod_r = prod_r @ R[i]
        embedding += prod_p @ start @ prod_r.conj().T / sqrt(2**m)
    require(
        np.array_equal(embedding.conj().T @ embedding, np.eye(m)),
        "np.array_equal(embedding.conj().T @ embedding, np.eye(m))",
    )
    require(
        np.array_equal(P @ embedding, embedding @ R),
        "np.array_equal(P @ embedding, embedding @ R)",
    )
    blocks = P[None, :] @ P[:, None]
    blockmat = blocks.transpose(0, 2, 1, 3).reshape(m * d, m * d)
    require(
        abs(np.max(abs(np.linalg.eigvalsh(blockmat))) - np.linalg.norm(chi, 2)) < 1e-11,
        "abs(np.max(abs(np.linalg.eigvalsh(blockmat))) - np.linalg.norm(chi,2)) < 1e-11",
    )
    c = max(
        np.linalg.norm(sum(s * A for s, A in zip(bits, R)), 2)
        for bits in product([1, -1], repeat=m)
    )
    K = max(c, np.linalg.norm(chi, 2)) / sqrt(m)
    require(K < sqrt(m), "K < sqrt(m)")
    levels = {s: [n for n in range(1 << m) if n.bit_count() == s] for s in range(m + 1)}
    energies = [-K, K * m]
    for s in range(m):
        zero = np.zeros((d, d))
        t = np.block(
            [
                [
                    P[(i ^ j).bit_length() - 1] if (i ^ j).bit_count() == 1 else zero
                    for i in levels[s]
                ]
                for j in levels[s + 1]
            ]
        )
        norm = np.linalg.norm(t, 2)
        require(
            norm**2 <= m + K * sqrt(m) * s + 1e-10, "norm**2 <= m + K*sqrt(m)*s + 1e-10"
        )
        energies.append(K * s - norm)
    require(
        abs(min(energies) + sqrt(m)) < 1e-10, "abs(min(energies) + sqrt(m)) < 1e-10"
    )
    eta = np.zeros((2, 1 << m, d, m), complex)
    eta[1, 0] = embedding / sqrt(m)
    psi = np.zeros_like(eta)
    psi[0, 0] = eta[1, 0] / sqrt(2)
    for i in range(m):
        psi[1, 1 << i] = -P[i] @ eta[1, 0] / sqrt(2 * m)

    def apply_drive(v, matrices):
        # A vector on the last two factors is stored as a coefficient matrix.
        out = np.zeros_like(v)
        for i, A in enumerate(matrices):
            out += v[:, np.arange(1 << m) ^ (1 << i)] @ A.T
        return out / c

    def apply_energy(v):
        out = np.zeros_like(v)
        for n in range(1 << m):
            out[0, n] += K * n.bit_count() * v[0, n]
            out[1, n] += K * (n.bit_count() - 1) * v[1, n]
            for i in range(m):
                dest = n ^ (1 << i)
                if n < dest:
                    out[1, dest] += P[i] @ v[0, n]
                    out[0, n] += P[i] @ v[1, dest]
        return out

    require(
        np.linalg.norm(apply_energy(psi) + sqrt(m) * psi) < 1e-12,
        "np.linalg.norm(apply_energy(psi) + sqrt(m)*psi) < 1e-12",
    )
    require(
        np.linalg.norm(apply_energy(eta) + K * eta) < 1e-12,
        "np.linalg.norm(apply_energy(eta) + K*eta) < 1e-12",
    )
    require(
        np.max(abs(np.linalg.svd(psi.reshape(-1, m), compute_uv=False) - 1 / sqrt(m)))
        < 1e-12,
        "np.max(abs(np.linalg.svd(psi.reshape(-1,m), compute_uv=False)-1/sqrt(m))) < 1e-12",
    )
    w = apply_drive(psi, R.transpose(0, 2, 1))
    amplitude = np.vdot(eta, w)
    require(
        abs(amplitude + sqrt(m) / (sqrt(2) * c)) < 1e-12,
        "abs(amplitude + sqrt(m)/(sqrt(2)*c)) < 1e-12",
    )
    require(
        np.vdot(w, apply_energy(w) + sqrt(m) * w).real
        >= (sqrt(m) - K) / (2 * K * K) - 1e-12,
        "np.vdot(w, apply_energy(w)+sqrt(m)*w).real >= (sqrt(m)-K)/(2*K*K)-1e-12",
    )
    incorrect = np.vdot(eta, apply_drive(psi, R))
    require(abs(incorrect) < 1e-12, "abs(incorrect) < 1e-12")
    print(
        f"{names}  K={K:.10f}  c={c:.10f}  transfer={amplitude.real:.10f}  without transpose={incorrect.real:.10f}"
    )


if __name__ == "__main__":
    test_entry_moments()
    gaussian_comparison()
    trace_numerators = signed_and_trace()
    compare_patterns(trace_numerators)
    test_coupling()
    physical_test(["II", "YI", "XZ", "IY"])
    physical_test(["II", "YI", "YI", "ZI"])
