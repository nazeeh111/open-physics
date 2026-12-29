"""Finite checks of the Pauli construction with logarithmic initial entropy.

Run offline with python3.13 -OB -Werror exchange.py. Only NumPy is needed.
Use three qubits per register. The case m=8 has d=m, and the two shorter
prefixes test d>m. The joint bound K is measured separately in each case.
These examples test the construction. Asymptotic existence needs the proof.
"""

from functools import reduce
from itertools import combinations
from math import comb, pi, sqrt

import numpy as np

I = np.eye(2)
X = np.array([[0, 1], [1, 0]])
Z = np.diag([1, -1])
Y = 1j * X @ Z
PAULI = {"I": I, "X": X, "Y": Y, "Z": Z}
WORDS = ["YYI", "YIY", "YXX", "ZYZ", "ZIX", "ZZX", "XZY", "IZX"]
TOL = 2e-10


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def close(x, y, label):
    error = np.max(abs(x - y))
    require(error <= TOL, (label, error))


def adj(a):
    return a.conj().swapaxes(-1, -2)


def parity(xs, mask):
    return np.array([(-1) ** (int(x) & mask).bit_count() for x in xs])


def paulis(m, bits):
    """Compute the commutation matrix and every signed sum independently."""
    words = WORDS[:m]
    R = np.array([reduce(np.kron, map(PAULI.get, word)) for word in words])
    d = R.shape[-1]
    chi = np.array(
        [
            [
                (-1)
                ** sum(a != b and "I" not in (a, b) for a, b in zip(u, v, strict=True))
                for v in words
            ]
            for u in words
        ]
    )
    close(R, adj(R), "Hermitian words")
    close(R @ R, np.eye(d), "involutions")
    pairs = R[:, None] @ R[None, :]
    close(pairs, chi[:, :, None, None] * pairs.swapaxes(0, 1), "signs")
    # Use R_i transposed on the auxiliary, including the odd-Y words.
    blocks = np.einsum("si,ijk->skj", 1 - 2 * bits, R)
    close(np.mean(blocks @ blocks, axis=0), m * np.eye(d), "signed second moment")
    values = abs(np.linalg.eigvalsh(blocks))
    c = values.max()
    K = max(c, abs(np.linalg.eigvalsh(chi)).max()) / sqrt(m)
    require(sqrt(m) <= c and K <= 2 < sqrt(m), "instance bounds")
    if m == 8:
        require(np.ptp(values.max(axis=1)) > 0.1, "sign-sensitive norm")
        close(values.min(), 0, "singular charger")
    return R, chi, K, blocks, c


def graph(R, chi, bits, toggle):
    """Intertwine the logical words with the physical private and edge qubits."""
    m, d, _ = R.shape
    n = len(bits)
    edges = [(i, j) for i, j in combinations(range(m), 2) if chi[i, j] == -1]
    x = [sum(1 << k for k, (a, _) in enumerate(edges) if i == a) for i in range(m)]
    z = [sum(1 << k for k, (_, b) in enumerate(edges) if i == b) for i in range(m)]
    require(2 ** len(edges) >= d, "room for the register on the edges")
    for i, j in combinations(range(m), 2):
        require((-1) ** (x[i] & z[j]).bit_count() == chi[i, j], "edge signs")

    # Work in the X basis on private sites. Private Z_i toggles label bit i.
    # For the ordered physical product P_S, the edge factors are X^x Z^z.
    # Store only the d possible edge rows of P_S J, where J embeds in rows 0:d.
    U = np.array([reduce(np.matmul, R[b.astype(bool)], np.eye(d)) for b in bits])
    xs, zs = bits @ x, bits @ z
    rows = xs[:, None] ^ np.arange(d)
    phase = np.array([parity(range(d), int(mask)) for mask in zs])
    E = phase[:, :, None] * adj(U) / sqrt(n)
    close(np.sum(adj(E) @ E, axis=0), np.eye(d), "physical isometry")
    for i, near in enumerate(toggle.T):
        close(rows ^ x[i], rows[near], "physical row permutation")
        signs = parity(rows.flat, z[i]).reshape(rows.shape)
        close(signs[:, :, None] * E, E[near] @ R[i], "P_i E = E R_i")
    return U, edges


def grid(m, K, edges, toggle):
    """Check the row-cat code and count the supplied physical supports."""
    rows = [{i * m + j for j in range(m)} for i in range(m)]
    cols = [{j * m + i for j in range(m)} for i in range(m)]
    row_masks = [sum(1 << j for j in row) for row in rows]
    col_masks = [sum(1 << j for j in col) for col in cols]
    n = len(toggle)
    basis = [
        sum(mask for i, mask in enumerate(row_masks) if b >> i & 1) for b in range(n)
    ]
    code = np.column_stack([np.ones(n), parity(range(n), n - 1)]) / sqrt(n)
    close(code.T @ code, I, "grid isometry")
    for i, near in enumerate(toggle.T):
        require(
            all(basis[j] ^ row_masks[i] == basis[h] for j, h in enumerate(near)),
            "row permutation",
        )
        close(code[near], code @ Z, "logical Z on each row")
        close(parity(basis, col_masks[i])[:, None] * code, code @ X, "logical X")
        for col in cols:
            require(len(rows[i] & col) == 1, "row-column anticommutation")

    # Number sites as grid, active, private, edges. Each flip coupling is
    # one norm-one term. The negative flag number is averaged over rows.
    a = m * m
    loads = np.zeros(a + 2 * m + len(edges))
    terms = []
    for i in range(m):
        graph_sites = {a + 2 * m + h for h, e in enumerate(edges) if i in e}
        sites = graph_sites | {a + i, a + m + i} | rows[i] | cols[i]
        terms.extend([(1, sites), (K, {a + i}), (K / m, rows[i])])
    for i, j in combinations(range(m), 2):
        terms.append((6 / m, rows[i] | rows[j] | cols[i] | cols[j]))
    for weight, sites in terms:
        loads[list(sites)] += weight
    k = max(len(s) for _, s in terms)
    require(k == 4 * m - 4 and np.all(loads > 0), "physical locality")
    close(loads.max(), 2 + K / m + 6 * (2 * m - 3) / m, "maximum site load")
    return k, loads.max()


def shifts(R, chi, bits, toggle, U, K):
    """Remove the graph register by the spin-controlled ordered product P_S.

    Left multiplication gives the signs of T. Right multiplication gives
    the signs of C after resolving the commuting P_i tensor R_i^T.
    """
    n, m = bits.shape
    idx = np.arange(n)
    left = 1 - 2 * ((bits @ np.triu(chi < 0)) % 2)
    right = 1 - 2 * ((bits @ np.tril(chi < 0)) % 2)
    for i, near in enumerate(toggle.T):
        close(R[i] @ U, left[:, i, None, None] * U[near], "left products")
        close(U @ R[i], right[:, i, None, None] * U[near], "right products")
    T, C = np.zeros((n, n)), np.zeros((n, n))
    T[toggle, idx[:, None]] = (1 - bits) * left
    C[toggle, idx[:, None]] = right
    close(C, C.T, "reduced charger")
    counts = bits.sum(axis=1)
    for s in range(m + 1):
        sub = T[:, counts == s]
        squared = np.linalg.eigvalsh(sub.T @ sub)[-1]
        require(squared <= m - 2 * s + K * sqrt(m) * s + TOL, ("T*T bound", s))
        require(sqrt(squared) <= sqrt(m) + K * s / 2 + TOL, ("T bound", s))
    return left, right, T, C


def gram(R, chi, bits, toggle, walsh):
    """Check the uncompressed T*T identity, including the diagonal correction."""
    n, m = bits.shape
    d = len(R[0])
    flip = np.eye(n)[toggle.T]
    up = flip * (1 - bits.T[:, None, :])
    close(
        walsh @ up @ walsh,
        (1 - 2 * bits.T[:, :, None]) * (np.eye(n) + flip) / 2,
        "creation is Z(I+X)/2 in the computational basis",
    )
    T = sum(np.kron(up[i], R[i]) for i in range(m))
    M = np.block([[b @ a for b in R] for a in R])
    diag = np.zeros_like(M)
    for i, r in enumerate(R):
        sl = slice(i * d, (i + 1) * d)
        diag[sl, sl] = r
    close(M, diag @ np.kron(chi, np.eye(d)) @ diag, "block conjugation")
    # Stack the spin annihilators; their squared column norm is N.
    down = adj(up)
    A = np.vstack(down)
    N = np.diag(bits.sum(axis=1))
    close(A.T @ A, N, "number operator")
    correction = sum(
        np.kron(up[i] @ down[j], R[j] @ R[i]) for i in range(m) for j in range(m)
    )
    close(adj(T) @ T, np.kron(m * np.eye(n) - 2 * N, np.eye(d)) + correction, "T*T")


def battery(T, counts, K, row, col):
    """One flag sector before adding the scalar disagreement penalty."""
    m = len(row)
    n = len(T)
    offset = np.array([(1 - row).mean(), (1 + row).mean()]) / 2
    H = np.diag((K * (counts - offset[:, None])).ravel())
    for i in range(m):
        a, b = (0, n) if row[i] == 1 else (n, 0)
        src = np.flatnonzero((np.arange(n) >> i & 1) == 0)
        dst = src ^ (1 << i)
        H[a + src, b + dst] = H[b + dst, a + src] = col[i] * T[dst, src]
    return H


def sectors(T, bits, K):
    """Cover every grid sector, including signs that reverse just some flips."""
    n, m = bits.shape
    counts = bits.sum(axis=1)
    # Signs relative to row/column zero. Each of the 2(m-1) independent
    # comparison generators contains a distinct non-reference line.
    signs = 1 - 2 * bits[::2]
    ones = signs[0]
    worst = np.inf
    # Column signs can be removed by a diagonal spin unitary. Test its
    # action for all columns and every possible spin flip at once.
    phases = 1 - 2 * ((bits @ ((1 - signs.T) // 2)) % 2)
    for i in range(m):
        near = np.arange(n) ^ (1 << i)
        close(phases[near] * phases, signs[:, i], "column sign removal")
    for row in signs:
        H = battery(T, counts, K, row, ones)
        # The signed occupation minus the flag bit is conserved.
        sector = (bits @ row - np.arange(2)[:, None]).ravel()
        close(H * (sector[:, None] - sector), 0, "flag sector decomposition")
        low = min(
            np.linalg.eigvalsh(H[np.ix_(sector == s, sector == s)])[0]
            for s in np.unique(sector)
        )
        classes = (row < 0).astype(int) + 2 * (signs < 0)
        sizes = (classes[:, :, None] == np.arange(4)).sum(axis=1)
        changed = m - sizes.max(axis=1)
        # Evaluate the two commuting agreement projectors and check against
        # the class count, including pairs disagreeing in both signs.
        disagree = sum(
            1 - (1 + row[i] * row[j]) * (1 + signs[:, i] * signs[:, j]) // 4
            for i, j in combinations(range(m), 2)
        )
        close(2 * disagree, m * m - (sizes**2).sum(axis=1), "disagreement projector")
        penalty = 6 * disagree / m
        require(np.all(2 * disagree >= m * changed), "disagreeing pairs")
        require(np.all(penalty >= (2 + K / m) * changed), "penalty coverage")
        worst = min(worst, low + min(penalty))
    close(worst, -sqrt(m), "global ground energy")
    return battery(T, counts, K, ones, ones)


def ceiling(T, C, bits, left, right, K, c):
    """Compute the physical commutator norm including all graph characters.

    The P_i tensor R_i^T commute; every sign pattern q occurs since a
    private X_i reverses just one sign. On this sector, the charger is
    D_q C D_q with D_q(S) = product of q_i over S. Conjugating the current
    by D_q makes the number contribution independent of q. Grid signs
    multiply q in the coupling contribution, permuting the same list.
    """
    n, m = bits.shape
    signs = 1 - 2 * bits
    counts = bits.sum(axis=1)
    number = 1j * K * C * (counts - counts[:, None])
    close(max(abs(np.linalg.eigvalsh(number))), K * c, "number commutator")
    coupling = signs * left * right
    for row, col, q in [(signs[0],) * 3, (signs[6], signs[10], signs[21])]:
        H = battery(T, counts, K, row, col)
        # Build the flag matrices directly, independently of the indexing
        # in battery(). In particular each negative offset is divided by m.
        direct = np.kron(I, K * np.diag(counts))
        for i in range(m):
            b = col[i] * X @ (I + row[i] * Z) / 2
            a = np.zeros_like(T)
            src = np.flatnonzero(bits[:, i] == 0)
            a[src ^ (1 << i), src] = left[src, i]
            term = np.kron(b, a)
            direct += term + term.T - K / m * np.kron(b @ b.T, np.eye(n))
        close(H, direct, "averaged flag Hamiltonian")
        phase = np.prod(q**bits, axis=1)
        D = np.tile(phase, 2)
        B = np.kron(I, phase[:, None] * C * phase)
        current = 1j * (B @ H - H @ B)
        theory = np.kron(I, number) + np.kron(Y, np.diag(coupling @ (q * row * col)))
        close(D[:, None] * current * D, theory, "commutator in grid sector")
    # Diagonalizing flag Y gives both signs of q. A quarter turn on the
    # active spins makes the number contribution real. Left multiplication
    # then preserves C and moves q through an entire orbit of equal norms.
    turn = 1j**counts
    close(turn.conj()[:, None] * number * turn, -K * C, "quarter turn")
    for i in range(m):
        near = np.arange(n) ^ (1 << i)
        close(left[:, i, None] * C[np.ix_(near, near)] * left[:, i], C, "left shifts")
        close(coupling[near], coupling * coupling[1 << i], "sign action")
    covered = set()
    norm = 0
    for q in signs:
        if tuple(q) not in covered:
            covered.update(map(tuple, coupling * q))
            eigen = np.linalg.eigvalsh(np.diag(coupling @ q) - K * C)
            norm = max(norm, max(abs(eigen)))
    require(len(covered) == n, "all graph characters")
    require(m - TOL <= norm <= m + K * c + TOL, "commutator bounds")
    return norm


def uncompressed(state, R, K):
    """Apply H directly in the X occupation basis, before the basis change."""
    n = state.shape[1]
    weights = np.array([j.bit_count() for j in range(n)])
    offset = weights - np.arange(2)[:, None]
    out = K * offset[:, :, None, None] * state
    for i, r in enumerate(R):
        src = np.flatnonzero((np.arange(n) >> i & 1) == 0)
        dst = src ^ (1 << i)
        out[1, dst] += r @ state[0, src]
        out[0, src] += r @ state[1, dst]
    return out


def reduced_pulse(psi, values, basis, eps, t):
    """Independent spectral formula for the extra flag, including zero modes."""
    initial = psi @ basis
    if eps is None:
        return ((initial * np.exp(-1j * t * values)) @ basis.T).reshape(-1, 1)
    r = np.sqrt((1 - eps) + eps * values**2)
    sine = t * np.sinc(t * r / np.pi)
    zero = (initial * (np.cos(t * r) - 1j * sqrt(1 - eps) * sine)) @ basis.T
    one = (initial * (-1j * sqrt(eps) * values * sine)) @ basis.T
    return np.column_stack([zero.ravel(), one.ravel()])


def delayed(full, psi, dark, values, basis, H, K, g):
    """For d=m=8, transfer one, two or three bits with the binomial clock.

    In the conjugated picture each eigenvalue of the drive gives a small
    clock matrix. Each clock position retains the full spin-flag vector.
    """
    m = full.shape[-1]
    r = m.bit_length() - 1
    delta = 1 / (4 * K)
    averages = []
    for j in range(r):
        # The high r-j bits are stored locally. Replacing each by a repeated
        # pair leaves the Schmidt weights unchanged.
        start = full.reshape(-1, 1 << j)
        close(adj(start) @ start, np.eye(1 << j) / (1 << j), "supplied bits")
        N = 4 * (r - j)
        tau = pi * N / 2
        k = np.arange(1, N + 1)
        off = np.sqrt(k * (N + 1 - k)) / N
        clock = np.diag(off, 1) + np.diag(off, -1)
        late = np.diag(np.arange(N + 1) >= N // 2)
        eig, vec = np.linalg.eigh(clock + (delta / tau) * values[:, None, None] * late)
        speed = abs(eig).max()
        require(1 - TOL <= speed <= 1 + delta / tau + TOL, "delayed norm")
        amps = np.einsum("vjk,vk,vk->vj", vec, np.exp(-1j * tau * eig), vec[:, 0, :])
        # Reflection leaves half the integrated central binomial probability.
        # The ideal transfer phase is one since N is divisible by four.
        p = (1 + comb(N, N // 2) ** 2 / 4**N) / 2
        err = abs(amps[:, -1] - (1 - 1j * delta * p * values)).max()
        require(err <= delta**2 / 2 + TOL, "delayed linearization")
        states = (((psi @ basis) * amps.T[:, None, :]) @ basis.T).reshape(N + 1, -1)
        close(np.linalg.norm(states), 1, "clock history")
        high = abs(np.vdot(dark, states[-1]))
        require(high >= delta / (4 * sqrt(2) * K), "delayed transition")
        gain = np.vdot(states, states @ H.T).real + sqrt(m)
        require(gain + TOL >= (sqrt(m) - K) * high**2, "unconditioned gain")
        # After an odd number of swaps exactly one pair is split. Its stored
        # bit is fair because each spin-flag component contains U_S Phi.
        split = states[1 : N // 2 : 2]
        gain += np.vdot(split, split).real / 2
        averages.append(gain / (tau * speed * g))
    print(
        "At m=8, delayed F(u)/u for 0, 1, 2 supplied bits is",
        *(f"{x:.7f}" for x in averages),
    )


def dynamics(R, U, blocks, H, C, K, c, g, norm, walsh):
    """Evolve in the full logical space by the signed computational blocks.

    Compare to evolution in the reduced sector where all P_i tensor R_i^T
    act by +1. The computational calculation retains the whole auxiliary.
    """
    n, d, _ = U.shape
    m = len(R)
    root = sqrt(m)
    phi = U / sqrt(d)
    psi = np.zeros((2, n))
    psi[0, 0] = 1 / sqrt(2)
    psi[1, 1 << np.arange(m)] = -1 / sqrt(2 * m)
    dark = np.zeros_like(psi)
    dark[1, 0] = 1
    full = psi[:, :, None, None] * phi
    columns = full.reshape(-1, d)
    close(adj(columns) @ columns, np.eye(d) / d, "initial Schmidt weights")
    close(uncompressed(full, R, K), -root * full, "ground vector")
    close(H @ dark.ravel(), -K * dark.ravel(), "dark level")
    close(np.vdot(dark, psi @ C.T), -sqrt(m / 2), "transition amplitude")
    drive = (psi @ C.T).ravel() / c
    energy = np.vdot(drive, H @ drive + root * drive).real
    require(energy >= (root - K) / (2 * K**2) - TOL, "one-step energy")
    witness = np.zeros_like(psi, dtype=complex)
    witness[:, 0] = np.array([1, 1j]) / sqrt(2)
    close(-2 * np.vdot(witness @ C.T, H @ witness.ravel()).imag, m, "current witness")

    # Transform only the active spins; the last axis will index an extra flag.
    def transform(a):
        return np.einsum("ij,fj...->fi...", walsh, a, optimize=True)

    source = transform(full)
    close(
        transform(np.einsum("sij,fsaj->fsai", blocks, source)),
        (psi @ C.T)[:, :, None, None] * phi,
        "charger on the actual input",
    )
    V = C / c
    values, basis = np.linalg.eigh(V)
    close(max(abs(values)), 1, "reduced charger norm")
    u = 0.25
    overlap = sqrt(m / 2) / c
    report = []
    for eps in (None, 0.01, 0.25, 1.0):
        if eps is None:
            b, A, W = 1, blocks / c, V
        else:
            b = 2
            A = sqrt(1 - eps) * np.kron(np.eye(d), Z) + sqrt(eps) * np.kron(
                blocks / c, X
            )
            W = sqrt(1 - eps) * np.kron(np.eye(n), Z) + sqrt(eps) * np.kron(V, X)
            square = (1 - eps) * np.eye(d) + eps * (blocks @ blocks) / c**2
            close(A @ A, np.kron(square, I), "perturbed square")
            require(np.linalg.eigvalsh(A @ A).min() >= 1 - eps - TOL, "square floor")
        eig, vec = np.linalg.eigh(A)
        close(abs(eig).max(), 1, "normalized speed")
        # The added flag starts in |0>. Match each signed block to its spin.
        initial = np.kron(source, np.eye(b)[0])
        unitary = (vec * np.exp(-1j * u * eig)[:, None, :]) @ adj(vec)
        out = transform(np.einsum("sij,fsaj->fsai", unitary, initial))
        energy_state = uncompressed(out, R, K)
        out = out.reshape(2, n, d, d, b)
        close(np.linalg.norm(out), 1, "unitary pulse")
        state = np.einsum("sij,fsijb->fsb", phi.conj(), out)
        close(out, state[:, :, None, None, :] * phi[None, :, :, :, None], "full pulse")
        y = state.reshape(2 * n, b)
        close(y, reduced_pulse(psi, values, basis, eps, u), "spectral pulse formula")
        lower = (
            u * overlap - u * u / 2
            if eps is None
            else sqrt(eps) * (u * overlap - u**3 / 6)
        )
        amplitude = abs(np.vdot(dark, state[:, :, -1]))
        require(amplitude + TOL >= lower > 0, "transition lower bound")
        require(
            lower >= (1 if eps is None else sqrt(eps)) * u / (2 * sqrt(2) * K),
            "uniform amplitude bound",
        )
        close(np.vdot(out, energy_state), np.vdot(y, H @ y), "direct energy")
        gain = (np.vdot(out, energy_state).real + root) / g
        require(gain + TOL >= (root - K) * amplitude**2 / g, "normalized gain")
        # Independent centered derivative against i[V,H].
        drive = state.reshape(2, n * b) @ W.T
        power = -2 * np.vdot(drive, H @ y).imag / g
        dt = 1e-5
        early, late = [
            reduced_pulse(psi, values, basis, eps, t) for t in (u - dt, u + dt)
        ]
        difference = np.vdot(late, H @ late).real - np.vdot(early, H @ early).real
        close(difference / (2 * dt * g), power, "power derivative")
        factor = 1 if eps is None else sqrt(eps)
        limit = factor * norm / (c * g)
        require(max(abs(power), gain / u) <= limit + TOL, "power ceiling")
        report.append(gain / u)
    close(report[-1], report[0], "extra flag at epsilon one")
    if m == d:
        delayed(full, psi, dark, values, basis, H, K, g)
    return report


def check(m):
    idx = np.arange(1 << m)
    bits = (idx[:, None] >> np.arange(m)) & 1
    toggle = idx[:, None] ^ (1 << np.arange(m))
    walsh = (1 - 2 * ((bits @ bits.T) % 2)) / sqrt(len(bits))
    R, chi, K, blocks, c = paulis(m, bits)
    U, edges = graph(R, chi, bits, toggle)
    k, g = grid(m, K, edges, toggle)
    left, right, T, C = shifts(R, chi, bits, toggle, U, K)
    if m <= 6:
        gram(R, chi, bits, toggle, walsh)
    H = sectors(T, bits, K)
    norm = ceiling(T, C, bits, left, right, K, c)
    avg = dynamics(R, U, blocks, H, C, K, c, g, norm, walsh)
    print(
        f"m={m}, k={k}, g={g:.6f}, K={K:.6f}, c={c:.6f}, "
        f"{4 ** (m - 1)} grid sectors, L={norm / (c * g):.6f}, "
        f"F(u)/u at u=1/4 gives {avg[0]:.7f} (epsilon=0.01 gives {avg[1]:.7f})."
    )


if __name__ == "__main__":
    for size in (5, 6, 8):
        check(size)
