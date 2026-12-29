"""Independent finite calculations for the disjoint exchange-cell bound.

Run with python3 -OB -Werror checks/banks.py and NumPy.
"""

import math
from itertools import product

import numpy as np

rng = np.random.default_rng(112358)
I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1, -1]).astype(complex)
P = [I, X, Y, Z]
L = np.array([[0, 0], [1, 0]], dtype=complex)
N = L @ L.T
tol = 1.0e-10


def close(a, b, context):
    err = np.max(np.abs(a - b))
    if not err < tol:
        raise ArithmeticError(f"{context} error = {err}")


def tensor(*items):
    out = np.array([[1]], dtype=complex)
    for a in items:
        out = np.kron(out, a)
    return out


def rmatrix(n):
    return (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))) / np.sqrt(n)


def opnorm(a):
    return np.linalg.norm(a, ord=2)


def check_markers():
    # Word types are 0 outside, 1 commuting hit, 2 anticommuting hit.
    # Scan from right to left, moving B to the far left in both versions.
    count = 0
    caught = False
    for length in range(10):
        for word in product(range(3), repeat=length):
            expected = 1 - (-1) ** word.count(2)
            single = 2 * (word.count(2) == 1 and word.count(1) == 0)
            # Matrix units indexed by path length. The off-diagonal operations
            # carry neither B nor its signs until they are needed explicitly.
            for version in (1, 2):
                parts = []
                for coeff, spec in ((2, "ha"), (2, "ah"), (-2, "hah")):
                    d = len(spec)
                    state = [1] + [0] * d
                    for t, sym in enumerate(word):
                        new = [0] * (d + 1)
                        for j, val in enumerate(state):
                            eps = 1
                            if version == 2 and "a" in spec[:j] and sym == 2:
                                eps = -1
                            if j in (0, d) or sym == 0:
                                new[j] += eps * val
                            if j == d or sym == 0 or (spec[j] == "a" and sym != 2):
                                continue
                            if version == 1 and spec[j] == "a":
                                eps *= (-1) ** word[t + 1 :].count(2)
                            new[j + 1] += eps * val
                        state = new
                    parts.append(coeff * state[-1])
                if single + sum(parts) != expected:
                    raise ArithmeticError((word, version, parts))
                caught |= single + sum(parts[:2]) != expected
            count += 1
    if not caught:
        raise ArithmeticError("Dropped triple marker was not detected")
    print(f"{count} words through length 9, both versions and triple-marker fault")


def check_convolution():
    # Sum over all ordered words by multiplying the actual transition
    # matrices on each cell. Here the single-visit coefficient has
    # already been averaged over the selector, axis and type.
    ident = np.eye(32, dtype=complex)
    labels = {
        (j, i): tensor(
            *(
                ([I] * 2 * j)
                + ([X, Z] if i == 0 else [I, X])
                + ([I] * (2 - 2 * j))
                + [I]
            )
        )
        for j in range(2)
        for i in range(2)
    }
    d = [sum(labels[j, i] for i in range(2)) / math.sqrt(2) for j in range(2)]
    words = []
    for q, axis in ((0, Y), (1, X), (1, Y), (2, X), (2, Z), (3, Y), (4, I)):
        aux = rmatrix(2)
        aux = (aux + aux.conj().T) / 2
        letter = [I] * 4
        if q < 4:
            letter[q] = axis
        words.append((q, tensor(*letter, aux)))
    norm = opnorm(sum(t for q, t in words))
    words = [(q, t / norm) for q, t in words]
    v = sum(t for q, t in words)

    # The identity on active qubits is not a visit to either cell.
    def amplitudes(j, i, spec, version):
        b = labels[j, i]
        result = {}
        for q, t in words:
            hit = q == 2 * j + 1 or (q == 2 * j and i == 0)
            anti = not np.allclose(b @ t, t @ b, atol=1e-13)
            for r in range(len(spec) + 1):
                eps = -1 if version == 2 and "a" in spec[:r] and anti else 1
                if not hit or (spec != "a" and r in (0, len(spec))):
                    result[r, r] = result.get((r, r), 0) + eps * t
                if r == len(spec) or not hit or (spec[r] == "a" and not anti):
                    continue
                update = b @ t if spec != "a" and spec[r] == "a" and version == 1 else t
                result[r, r + 1] = result.get((r, r + 1), 0) + eps * update
        return result

    total = 0
    for cells in ((0,), (1,), (0, 1)):
        expected = []
        power = ident
        for n in range(1, 7):
            power = power @ v
            val = power
            for j in cells:
                val = d[j] @ val - val @ d[j]
            expected.append(val)
        for version in (1, 2):
            got = [np.zeros_like(ident) for _ in expected]
            for tup in product(
                product(range(2), ("a", "ah", "ha", "hah")), repeat=len(cells)
            ):
                specs = {j: it for j, it in zip(cells, tup, strict=True)}
                terminal = tuple(len(spec) for i, spec in tup)
                outside = ident.copy()
                for j, (i, spec) in specs.items():
                    outside *= (-1 if spec == "hah" else 1) * math.sqrt(2)
                    if spec == "a" or version == 2:
                        outside = outside @ labels[j, i]
                # Build a matrix per local transition. For the idle
                # diagonal, combine disjoint cell restrictions additively.
                maps = [
                    amplitudes(j, i, spec, version) for j, (i, spec) in specs.items()
                ]
                history = {(0,) * len(cells): ident}
                for n in range(len(expected)):
                    nxt = {}
                    for state, z in history.items():
                        diag = (1 - len(cells)) * v
                        for l, idx in enumerate(state):
                            diag = diag + maps[l][idx, idx]
                            if (idx, idx + 1) in maps[l]:
                                shifted = state[:l] + (idx + 1,) + state[l + 1 :]
                                nxt[shifted] = (
                                    nxt.get(shifted, 0) + maps[l][idx, idx + 1] @ z
                                )
                        nxt[state] = nxt.get(state, 0) + diag @ z
                    history = nxt
                    if terminal in history:
                        got[n] += outside @ history[terminal]
            for n in range(len(expected)):
                close(
                    got[n],
                    expected[n],
                    f"convolution {cells}, version {version}, length {n + 1}",
                )
                total += 1
    print(f"{total} full matrix commutator identities with two cells through length 6")


def check_selector():
    p = 0.25
    radius = (1 + p) / (1 - p)
    r = 1 / radius
    theta = np.arange(1024) * 2 * np.pi / 1024
    z = radius * np.exp(1j * theta)
    law = ((1 - r**2) / (1 - 2 * r * np.cos(theta) + r**2) - p) / len(theta)
    close(law.sum() + p, 1, "selection probability")
    for n in range(1, 15):
        close(law @ (z**n), 1, f"selection moment {n}")
    if not np.min(law) > -tol:
        raise ArithmeticError("negative measure")
    print("Poisson selector moments 1 to 14")


def check_transpose():
    # Two cells and a common auxiliary. Each cell has one shared qubit,
    # two private sites on label 0 and one on label 1. Transposition
    # reverses only the physical qubits, leaving the auxiliary unmoved.
    b = [tensor(X, Z, X, I), tensor(Z, I, I, Z)]
    choice = [
        [tensor(I, Y, I, I), tensor(I, I, Y, I)],
        [tensor(I, I, I, Y)],
    ]
    chi = np.array([[1, -1], [-1, 1]])
    n = 16 * 16

    def pt(a):
        return a.reshape(n, 2, n, 2).transpose(2, 1, 0, 3).reshape(2 * n, 2 * n)

    e, c = {}, {}
    for u in product(range(2), repeat=2):
        i, j = u
        c[u] = sum(tensor(s, t, rmatrix(2)) for s in choice[i] for t in choice[j])
        e[u] = tensor(b[i], b[j], I) @ c[u]
        close(
            pt(e[u]).conj().T @ pt(e[u]),
            c[u].conj().T @ c[u],
            "transpose column",
        )
    total = sum(e.values())
    obs = pt(total.conj().T @ total)
    rhs = 0
    bad = 0
    for u, v in product(e, repeat=2):
        term = pt(e[u]).conj().T @ pt(e[v])
        rhs += chi[u[0], v[0]] * chi[u[1], v[1]] * term
        bad += chi[u[0], v[0]] * term
    close(obs, rhs, "two-cell transpose")
    if np.linalg.norm(obs - bad) < 0.1:
        raise ArithmeticError("Missing second set of signs was not detected")
    print("Two-cell transpose identity with eight physical qubits, missing-sign fault")


def check_clipping():
    # All physically possible comparison sectors are included. Common
    # choices of flag X and Z signs are fixed using the first representative.
    m, k = 4, 1.5
    chi = np.array([[1 if np.allclose(a @ b, b @ a) else -1 for a in P] for b in P])
    close(opnorm(chi), 2, "sign norm")
    n = 2 ** (m + 2)
    ident = np.eye(n, dtype=complex)
    number = sum(tensor(*([I] * i + [N] + [I] * (m + 1 - i))) for i in range(m))
    vacuum = np.diag(np.diag(number) == 0).astype(complex)
    lowest = float("inf")
    largest = -float("inf")
    count = 0
    for suffix in product(list(product((-1, 1), repeat=2)), repeat=m - 1):
        signs = ((1, 1),) + suffix
        d = np.zeros_like(ident)
        flag = np.zeros_like(ident)
        for i, (sx, sz) in enumerate(signs):
            lift = sx * (X - 1j * sz * Y) / 2
            term = tensor(*([I] * i + [L] + [I] * (m - i - 1) + [lift, P[i]]))
            d += (term + term.conj().T) / np.sqrt(m)
            flag += tensor(*([I] * m + [lift @ lift.conj().T, I])) / m
        dis = sum(a != b for a in signs for b in signs) / (2 * m)
        g = number - flag + vacuum @ flag
        h = np.sqrt(m) * (d + ident) + k * (number - flag) + 6 * dis * ident
        vals, vecs = np.linalg.eigh(d + ident)
        f = (vecs * (vals**2 / (1 + vals**2))) @ vecs.conj().T
        # Proof gives coefficient 4 on f, 2/m+K/sqrt(m) on the
        # positive part before rescaling and 5*2h/sqrt(m) on mismatch.
        maj = 4 * np.sqrt(m) * f + (2 / np.sqrt(m) + 2 * k) * g
        maj += (26 + (2 / np.sqrt(m) + k) * 2 / m) * dis * ident
        largest = max(largest, np.linalg.eigvalsh(h - maj)[-1])
        eig, states = np.linalg.eigh(h)
        lowest = min(lowest, eig[0])
        if dis:
            if eig[0] < tol:
                raise ArithmeticError("comparison sector became a ground sector")
        else:
            close(eig[:2], 0, "ground multiplicity")
            close((d + ident) @ states[:, :2], 0, "coupling ground")
            close(g @ states[:, :2], 0, "number ground")
        count += 1
    close(lowest, 0, "ground energy")
    if largest > tol:
        raise ArithmeticError(f"clipping error {largest}")
    print(
        f"All {count} comparison sectors at m=4, maximal clipping error {largest:.3g}"
    )


def check_physical_charge():
    # One m=2 physical cell on 9 qubits (two spins, two private
    # qubits, one pair and four grid sites) and a single ancillary qubit.
    # Logical comparison sectors are never imposed when forming the matrix.
    m, k = 2, 1.1
    # P1 and P2 anticommute here. The asymptotic commutation bound is
    # unnecessary at this size, so check the exact ground directly first.
    n = 2**9
    ident = np.eye(n, dtype=complex)

    def word(mapping):
        return tensor(*(mapping.get(i, I) for i in range(9)))

    x = [word({5 + i: Z, 7 + i: Z}) for i in range(2)]
    z = [word({5 + 2 * i: X, 6 + 2 * i: X}) for i in range(2)]
    h = np.zeros_like(ident)
    d = np.zeros_like(ident)
    for i in range(2):
        flag = x[i] @ (ident + z[i]) / 2
        interaction = flag @ word({i: L, 2 + i: Z, 4: (X, Z)[i]})
        d += (interaction + interaction.conj().T) / np.sqrt(m)
        h += k * (word({i: N}) - (ident - z[i]) / (2 * m))
    h += np.sqrt(m) * d
    h += (6 / m) * (ident - (ident + x[0] @ x[1]) @ (ident + z[0] @ z[1]) / 4)
    energy, vectors = np.linalg.eigh(h)
    close(energy[0], -np.sqrt(m), "direct physical energy")
    ground = vectors[:, :2]
    close((d + ident) @ ground, 0, "direct physical coupling")
    # Several noncommuting directions mix active, grid and register sites.
    choices = [
        (0, X, X),
        (0, Y, Z),
        (2, X, Y),
        (3, Y, Y),
        (4, Y, X),
        (5, Z, Y),
        (7, X, X),
        (8, Z, Z),
    ]
    v = sum(
        (1 + j / 20) * tensor(word({site: axis}), aux)
        for j, (site, axis, aux) in enumerate(choices)
    )
    v += tensor(ident, (X + Y) / 3)
    eig, mat = np.linalg.eigh(v)
    eig /= np.max(np.abs(eig))
    inp = np.kron(ground[:, 0], np.array([1, 1j]) / math.sqrt(2))

    def evolve(x, t):
        return mat @ (np.exp(-1j * eig * t) * (mat.conj().T @ x))

    d = tensor(d, I)
    h = tensor(h, I)
    gains = []
    for t in (0.3, 1.0, 2.5):
        out = evolve(inp, t)
        residual = d @ out - evolve(d @ inp, t)
        close(residual, (np.eye(n * 2) + d) @ out, "mixed moment ground identity")
        gains.append(np.vdot(out, h @ out).real + np.sqrt(m))
    if not all(g > 0 for g in gains):
        raise ArithmeticError(gains)
    print("Physical m=2 charger touching private, shared, active and flag sites")
    print("Energies at u=0.3,1,2.5 above ground", [round(float(g), 8) for g in gains])


if __name__ == "__main__":
    check_markers()
    check_selector()
    check_convolution()
    check_transpose()
    check_clipping()
    check_physical_charge()
