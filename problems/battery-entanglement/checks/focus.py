"""Finite focused and delayed transfers. Run python3.13 -OB -Werror focus.py.

NumPy only. Use the m=4 exchange Hamiltonian on the logical code and track
the reference swaps as permutations of physical qubits. These fixed examples
test finite estimates and do not establish asymptotic growth.
"""

from math import comb, pi, sqrt

import numpy as np


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def close(x, y, label):
    error = np.max(abs(x - y))
    require(error < 2e-10, (label, error))


def exchange():
    """Four anticommuting words give K=1 and c*=2, including all signs."""
    I = np.eye(2)
    X, Z = I[::-1], np.diag([1, -1])
    Y = 1j * X @ Z
    R = np.array([np.kron(X, I), np.kron(Y, I), np.kron(Z, X), np.kron(Z, Y)])
    chi = 2 * np.eye(4) - 1
    close(R, R.conj().transpose(0, 2, 1), "Hermitian words")
    close(R @ R, np.eye(4), "involutions")
    products = R[:, None] @ R[None, :]
    close(products, chi[:, :, None, None] * products.swapaxes(0, 1), "signs")
    close(abs(np.linalg.eigvalsh(chi)), 2, "commutation norm")
    spins = np.arange(16)
    bits = (spins[:, None] >> np.arange(4)) & 1
    sums = np.einsum("si,ijk->sjk", 1 - 2 * bits, R)
    close(sums @ sums, 4 * np.eye(4), "every signed square")

    # Spin labels are in the X basis. Rows index flag, spins, register.
    flips = [np.eye(16)[spins ^ (1 << i)] for i in range(4)]
    T = sum(np.kron(flips[i] * (1 - bits[:, i]), R[i]) for i in range(4))
    N = np.kron(np.diag(bits.sum(axis=1)), np.eye(4))
    H = np.block([[N, T.conj().T], [T, N - np.eye(64)]]) + 2 * np.eye(128)
    vacuum = np.kron(np.eye(16)[0, :, None], np.eye(4)) / 2
    psi = np.vstack([vacuum, -T @ vacuum / 2]) / sqrt(2)
    eta = np.vstack([0 * vacuum, vacuum])
    close(np.linalg.eigvalsh(H)[0], 0, "shifted ground energy")
    close(H @ psi, 0, "ground input")
    close(H @ eta, eta, "unit excitation gap")
    close(psi.conj().T @ psi, np.eye(4) / 4, "reference weights")

    def pulse(x):
        # R_i^T on the last tensor factor acts by right multiplication by R_i.
        return sum(x[..., np.arange(128) ^ (4 << i), :] @ R[i] for i in range(4)) / 2

    w = pulse(psi)
    close(pulse(w), psi, "W squared")
    close(np.vdot(eta, w), -1 / sqrt(2), "transfer matrix element")
    close(np.vdot(w, H @ w), 2, "excitation energy")
    return H, psi, eta, pulse


def focused():
    """Tridiagonalize multiplication by j/D with two orthogonalization passes."""
    A, r = 32, 2
    D = A * r
    j = np.arange(1 - D, D)
    weights = (D - abs(j)) / D**2
    n = len(j)
    rows = np.empty((n, n))
    rows[0] = np.sqrt(weights)
    for i in range(1, n):
        v = (j / D) * rows[i - 1]
        for _ in range(2):
            v -= (rows[:i] @ v) @ rows[:i]
        rows[i] = v / np.linalg.norm(v)
    close(rows @ rows.T, np.eye(n), "Krylov basis")
    J = (rows * (j / D)) @ rows.T
    edges = np.diag(J, 1)
    require(np.all(edges > 0), "positive Jacobi edges")
    chain = np.diag(edges, 1) + np.diag(edges, -1)
    close(J, chain, "tridiagonal clock")
    e, V = np.linalg.eigh(chain)
    close(e, j / D, "Jacobi spectrum")
    close(V[0] ** 2, weights, "triangular spectral measure")

    def head(t):
        return (np.exp(1j * t[:, None] * e) * V[0]) @ V[: 2 * r].T

    # Uniform quadrature is exact for these harmonics of degree at most n-1.
    period = 2 * pi * D
    grid = period * np.arange(n) / n
    q = head(grid)
    f = abs(np.exp(1j * grid[:, None] * np.arange(D) / D).mean(axis=1)) ** 2
    close(q[:, 0], f, "return amplitude")
    close(period * q[:, 0].mean(), 2 * pi, "return integral")
    mass = period * np.sum(abs(q) ** 2) / n
    close(mass, period * np.sum(V[: 2 * r] ** 2 * weights), "period projection")
    require(mass <= 4 * pi * r, "integrated projection bound")

    times = np.linspace(D, 2 * D, 129)
    tau = times[np.argmin(np.linalg.norm(head(times), axis=1))]
    ideal = V @ (np.exp(1j * tau * e) * V[0])
    start = ideal.copy()
    start[: 2 * r] = 0
    loss = np.linalg.norm(ideal - start) ** 2
    start /= np.linalg.norm(start)
    require(0 < loss <= 4 * pi / A, "projected mass")
    close(np.linalg.norm(start - ideal) ** 2, 2 - 2 * sqrt(1 - loss), "tail distance")
    # Integrate the Fourier expansion of f^2 exactly.
    a = tau * np.dot(
        np.convolve(weights, weights), np.sinc(np.arange(1 - n, n) * tau / (pi * D))
    )
    require(1 / 3 <= a <= 2 * pi, "finite pulse integral")
    return chain, tau, ideal, start, a


def delayed(r):
    n = 4 * r
    i = np.arange(1, n + 1)
    edges = np.sqrt(i * (n + 1 - i)) / n
    J = np.diag(edges, 1) + np.diag(edges, -1)
    tau = pi * n / 2
    e, V = np.linalg.eigh(J)
    zero = np.eye(n + 1)[0]
    close((V[-1] * np.exp(-1j * tau * e)) @ V.T, (-1j) ** n * zero, "perfect transfer")
    nodes, weights = np.polynomial.legendre.leggauss(32)
    t = tau * (1 + nodes[:, None]) / 2
    probs = abs((np.exp(-1j * t * e) * V[0]) @ V.T) ** 2
    k = np.arange(n + 1)
    q = np.sin(t / n) ** 2
    close(
        probs,
        [comb(n, j) for j in range(n + 1)] * q**k * (1 - q) ** (n - k),
        "binomial law",
    )
    p = weights @ probs[:, n // 2 :].sum(axis=1) / 2
    close(p, (1 + comb(n, n // 2) ** 2 / 4**n) / 2, "mean including midpoint")
    require(p >= 0.5, "late-drive weight")
    return J, tau, zero, zero, tau * p


def swaps(r, counts, start, selected, psi):
    """Column k occupies one physical (reference, copy) label per position."""
    k = np.arange(4)
    size = 4**r
    ref = sum(3 * ((k >> i) & 1) << (2 * i) for i in range(r))
    copy = (k >> r) * size  # Any bits supplied initially are already auxiliary.
    state = np.zeros((len(psi), size, size * (4 >> r)), complex)
    state[:, ref, copy] = psi
    matrix = state.reshape(-1, state.shape[-1])
    spectrum = np.linalg.eigvalsh(matrix.conj().T @ matrix)
    rank = 4 >> r
    close(
        spectrum,
        np.repeat([0.0, 1 / rank], [len(spectrum) - rank, rank]),
        "input Schmidt weights",
    )
    close(start[counts > 0], 0, "no initial swaps")

    mask = (1 << counts[:, None]) - 1
    left, right = ref & ~mask, copy | (ref & mask)
    labels = left + size * right
    require(np.all(np.diff(np.sort(labels, axis=1), axis=1) > 0), "distinct labels")
    for j, change in enumerate(np.diff(counts)):
        require(abs(change) <= 1, "one battery qubit per edge")
        bit = (1 << min(counts[j : j + 2])) if change else 0
        flip = (left[j] ^ right[j]) & bit
        close(labels[j + 1], labels[j] ^ (flip + size * flip), "physical SWAP")
    close(left[selected], 0, "blank reference under drive")
    close(right[selected], copy + ref, "encoded copy under drive")
    pairs = sum(((left >> (2 * i)) ^ (left >> (2 * i + 1))) & 1 for i in range(r))
    close(pairs[counts == 0], 0, "pair ground input")
    return pairs


def check(focus, r):
    H, psi, eta, pulse = exchange()
    J, tau, ideal, start, integral = focused() if focus else delayed(r)
    pos = np.arange(len(J))
    target = 0 if focus else len(J) - 1
    selected = pos == 0 if focus else pos >= 2 * r
    counts = np.maximum(2 * r - pos, 0) if focus else np.minimum(pos, 2 * r)
    pairs = swaps(r, counts, start, selected, psi)
    rate = 0.005 if focus else 0.25 / tau
    angle = rate * integral
    bound = 4 * pi**2 * rate**2 if focus else (rate * tau) ** 2 / 2

    # All spectral sectors of W, including its zero extension off the code.
    signs = np.array([1, -1, 0])
    e, V = np.linalg.eigh(J + rate * signs[:, None, None] * np.diag(selected))
    speed = abs(e).max()
    require(abs(e[2]).max() - rate <= speed <= 1 + rate, "charger norm")

    def clocks(t, source):
        coeff = np.exp(-1j * t * e) * (V.transpose(0, 2, 1) @ source)
        return (V @ coeff[..., None])[..., 0]

    endpoint = clocks(tau, ideal)[:, target]
    close(endpoint[2], 1, "free arrival")
    error = max(abs(endpoint - (1 - 1j * angle * signs)))
    require(0 < error <= bound, "operator Duhamel bound")
    distance = np.linalg.norm(start - ideal)
    require(
        max(abs(clocks(tau, start)[:, target] - endpoint)) <= distance + 1e-12,
        "unitary replacement",
    )
    w = pulse(psi)

    def state(t):
        plus, minus = clocks(t, start)[:2, :, None, None]
        return (plus * (psi + w) + minus * (psi - w)) / 2

    close(state(0), start[:, None, None] * psi, "joint initial state")
    x = state(tau)
    close(np.linalg.norm(x), 1, "unconditional state")
    z = x[target]
    require(
        np.linalg.norm(z - psi + 1j * angle * w) <= bound + distance, "endpoint vector"
    )
    require(np.linalg.norm(z) < 1 - 1e-9, "weight away from endpoint")

    # Sum over every clock position. The SWAP on an edge preserves the
    # column label k verified above, even for a half-transferred pair.
    def energy(y):
        return np.vdot(y, H @ y + pairs[:, None, :] * y).real

    gain = energy(x)
    require(gain > np.vdot(z, H @ z).real > 0, "gain outside endpoint")
    Cx = (J @ x.reshape(len(J), -1)).reshape(x.shape)
    Cx[selected] += rate * pulse(x[selected])
    main = -2 * np.vdot(Cx, H @ x).imag
    extra = -2 * np.vdot(Cx, pairs[:, None, :] * x).imag
    require(abs(extra) <= 2 * r, "pair power")
    dt = 1e-4
    close(
        (energy(state(tau + dt)) - energy(state(tau - dt))) / (2 * dt),
        main + extra,
        "unconditional energy derivative",
    )
    if focus:
        close(main, -2 * rate * np.vdot(pulse(z), H @ z).imag, "local current")
        leading = 2 * rate * angle * np.vdot(w, H @ w).real
        # Centering H bounds ||[W,H]|| by its spectral width.
        limit = (
            rate
            * np.ptp(np.linalg.eigvalsh(H))
            * (angle**2 + (2 + angle) * (bound + distance))
        )
        require(
            abs(main - leading) <= limit < leading and main + extra > 0, "peak error"
        )
    else:
        amplitude = abs(np.vdot(eta, z))
        require(amplitude >= 0.25 / (2 * sqrt(2)) - bound, "delayed excitation")
        require(gain / tau >= amplitude**2 / tau > 0, "unconditional average")
    print(
        f"{'focused' if focus else 'delayed'} r_transfer={r} t={tau:.6f} "
        f"error={error:.7g} gain/t={gain / tau:.8g} power={main + extra:.8g}"
    )


if __name__ == "__main__":
    check(True, 2)
    check(False, 2)
    check(False, 1)
