"""Finite checks of the shared-register charger. Run python3.13 -OB -Werror shared.py.

Use actual complex register amplitudes for the small examples. Independently
compute the same observables by counting occupied rows for larger examples.
The all-sector ground bound and the asymptotic result require the proof.
"""

from functools import reduce
from itertools import combinations, permutations, product
from math import comb, perm, pi, sqrt

import numpy as np

TOL = 2e-10


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def close(x, y, label):
    error = np.max(abs(x - y))
    require(error <= TOL, (label, error))


def adj(a):
    return a.conj().swapaxes(-1, -2)


def radial(d, m):
    n = np.arange(d)
    off = np.sqrt((n + 1) * (d - n) * (m - n))
    h = np.diag(8 * np.arange(d + 1)) + np.diag(off, 1) + np.diag(off, -1)
    e, u = np.linalg.eigh(h)
    close(h @ u[:, 0], e[0] * u[:, 0], "radial eigenpair")
    require(e[0] <= d * (4 - sqrt(m - d)) + TOL, "trial energy")
    return e[0], u[:, 0], off


def words(d, m):
    """The register and auxiliary use the same basis, including imaginary words."""
    r = (d + m + 1) // 2
    x = np.array([[0, 1], [1, 0]])
    z = np.diag([1, -1])
    generators = np.array(
        [
            reduce(np.kron, [z] * i + [p] + [np.eye(2)] * (r - i - 1))
            for i in range(r)
            for p in (x, 1j * x @ z)
        ]
    )
    p = 1j * generators[:d, None] @ generators[None, d : d + m]
    close(p, adj(p), "Hermitian words")
    close(p @ p, np.eye(2**r), "involutions")
    for (a, i), (b, j) in combinations(np.ndindex(d, m), 2):
        sign = -1 if a == b or i == j else 1
        close(p[a, i] @ p[b, j], sign * p[b, j] @ p[a, i], "edge signs")
    return p


def controls(aux):
    """All earlier sign choices, including nonorthogonal reflection axes."""
    d, m, dim, _ = aux.shape
    y = np.array(list(product((-1, 1), repeat=m))) / sqrt(m)
    pulses = np.einsum("si,aijk->asjk", y, aux)
    close(pulses, adj(pulses), "Hermitian pulses")
    close(pulses @ pulses, np.eye(dim), "unit pulse norm")
    # An overall sign drops out of conjugation. Keep one of each pair.
    pulses, y = pulses[:, y[:, 0] > 0], y[y[:, 0] > 0]
    reflections = np.eye(m) - 2 * y[:, :, None] * y[:, None, :]
    prefix, rot = np.eye(dim)[None], np.eye(m)[None]
    for a, row in enumerate(aux):
        transformed = prefix[:, None] @ row @ adj(prefix[:, None])
        close(transformed, np.einsum("bji,jkl->bikl", rot, row), "reflection order")
        diff = transformed - row
        gram = (adj(diff) @ diff).mean(axis=1)
        coeff = ((rot - np.eye(m)) ** 2).sum(axis=(1, 2)) / m
        close(gram, coeff[:, None, None] * np.eye(dim), "commutator on all vectors")
        require(coeff.max() <= 4 * a / m + TOL, "commutator bound")
        if a + 1 < d:
            prefix = (pulses[a, :, None] @ prefix).reshape(-1, dim, dim)
            rot = (reflections[:, None] @ rot).reshape(-1, m, m)


# Key by flag mask and active spin mask in the X basis. Each coefficient is
# a matrix with battery register rows and auxiliary columns.
def lift(p, u):
    d, m, dim, _ = p.shape
    psi, targets = {}, [{} for _ in range(d)]
    c = [u[n] / sqrt(dim * comb(d, n) * perm(m, n)) for n in range(d + 1)]
    for n in range(d + 1):
        for rows in combinations(range(d), n):
            flags = sum(1 << a for a in rows)
            for cols in permutations(range(m), n):
                x, word = 0, np.eye(dim)
                for a, i in zip(rows, cols, strict=True):
                    x |= 1 << (a * m + i)
                    word = word @ p[a, i]
                psi[flags, x] = c[n] * word
                for a in range(d):
                    if not flags >> a & 1:
                        targets[a][flags | (1 << a), x] = sqrt(m) * c[n + 1] * word
    return psi, targets


def apply_h(psi, p):
    """Keep all outputs, including repeated-column terms outside the lift."""
    m = p.shape[1]
    out = {}
    for (f, x), v in psi.items():
        out[f, x] = out.get((f, x), 0) + 8 * x.bit_count() * v
        for a, row in enumerate(p):
            for i, word in enumerate(row):
                j = a * m + i
                if (f >> a & 1) == (x >> j & 1):
                    dst = (f ^ (1 << a), x ^ (1 << j))
                    out[dst] = out.get(dst, 0) + word @ v
    return out


def pulse(psi, a, row):
    m = len(row)
    out = {}
    for (f, x), v in psi.items():
        for i, op in enumerate(row):
            dst = (f, x ^ (1 << (a * m + i)))
            out[dst] = out.get(dst, 0) + v @ op.T / sqrt(m)
    return out


def inner(x, y):
    value = sum(np.vdot(v, y[key]) for key, v in x.items() if key in y)
    close(value.imag, 0, "real expectation")
    return value.real


def distance2(x, y):
    return sum(np.sum(abs(x.get(k, 0) - y.get(k, 0)) ** 2) for k in x.keys() | y.keys())


def trace_mean(m, s):
    """Mean trace of s reflections weighted by the squared matching amplitude.

    In a signed block the s occupied rows form a wedge of unit sign vectors
    projected off the fixed columns. Its squared norm is a Gram determinant.
    Expand the reflection product. Selecting k>0 factors yy^T gives a k-cycle
    of dot products. In the two matching copies, signs cancel for a constant
    cycle label (m choices), or for t>=2 changes following a cyclic permutation
    of t columns (two orientations with sign (-1)^(t-1)). The weight is thus
    [m + 2 sum_{t=2}^k binom(k,t)(-1)^(t-1)]/m^k = (m+2-2k)/m^k.
    """
    b = 1 - 2 / m
    return (m + 2) * b**s - 2 + 4 * s / m * b ** np.maximum(0, s - 1)


def trace_test():
    for m, fixed, s in ((4, 0, 4), (5, 1, 3)):
        # Reversing a whole row preserves both the weight and reflection.
        axes = np.array([(1, *v) for v in product((-1, 1), repeat=m - 1)]) / sqrt(m)
        y = axes[np.indices((len(axes),) * s).reshape(s, -1).T]
        proj = y[:, :, fixed:]
        weights = np.linalg.det(proj @ adj(proj))
        close(weights.mean(), perm(m - fixed, s) / m**s, "matching weight")
        rot = np.eye(m)
        for v in y.swapaxes(0, 1):
            rot = (np.eye(m) - 2 * v[:, :, None] * v[:, None, :]) @ rot
        close(
            np.average(np.trace(rot, axis1=1, axis2=2), weights=weights),
            trace_mean(m, s),
            "weighted reflection trace",
        )


def predicted(d, m, e, u, off):
    """Conditional means with n other occupied rows, s of them among h earlier rows.

    In a signed block let D project off the occupied n-plane and O be the
    product of earlier reflections. Put F(A)=sum_i xi(A e_i) xi(O e_i).
    The beta vacuum uses F(D), while the exchange correction pairs it with
    F(2D-I). The free-column restriction is half the sum of the matching
    word and its conjugate by the column word. This gives D in place of 2D-I.
    With only occupied reflections, O fixes the q-dimensional free space.
    Thus F(D)=q I and the normalized trace of F(2D-I) is 2q-tr(O).
    Each empty row averages a vector by 1-2/m and a bivector by 1-4/m.
    In the two trace products the equal-index terms contribute q unchanged.
    The spin penalty changes by 8 times one minus twice the vacuum probability.
    """
    n, s = np.arange(d), np.arange(d)
    q = m - n
    beta = (n + 1) * u[1:] ** 2 / d
    coupling = 2 * u[:-1] * u[1:] * off / d
    close(coupling.sum() + 8 * beta.sum(), e / d, "initial row")
    prob = np.zeros((d, d))
    prob[:, 0] = 1
    trace = trace_mean(m, s)
    result = []
    for h in range(d):
        empty = np.maximum(h - s, 0)
        linear = (1 - 2 / m) ** empty
        pair = (1 - 4 / m) ** empty
        vacuum = beta @ ((1 + (q - 1) * (prob @ pair)) / m)
        residual = beta @ (1 + m / q - 2 * (prob @ linear))
        correction = (1 + (2 * q - 1) * (prob @ pair) - prob @ (trace * pair)) / m
        gain = 8 * (1 - 2 * vacuum) - coupling @ correction
        require(residual <= 9 * d / (m - d) * beta.sum() + TOL, "vacuum vector bound")
        require(beta.sum() - vacuum <= residual + TOL, "leakage bound")
        final = coupling @ (1 - correction)
        require(abs(final) <= 3 * sqrt(d * m / (m - d)) + TOL, "exchange bound")
        result.append((vacuum, residual, gain))
        if h + 1 < d:
            # Draw the next row without replacement.
            moved = prob * ((n[:, None] - s) / (d - 1 - h))
            prob -= moved
            prob[:, 1:] += moved[:, :-1]
            require(prob.min() >= 0, "negative conditional mass")
            close(prob.sum(axis=1), 1, "conditional probabilities")
    return np.array(result)


def clock(gram, aux, energies):
    """Swap one physical bit at a time, then traverse the verified pulse history."""
    dim = len(gram)
    r = dim.bit_length() - 1
    d = len(aux)
    double = np.array(
        [sum(1 << (2 * i) for i in range(r) if x >> i & 1) for x in range(dim)]
    )
    ref = code = 3 * double
    copy = np.zeros(dim, int)
    costs = []
    for j in range(2 * r + 1):
        _, ids = np.unique(copy, return_inverse=True)
        rank = 1 << ((j + 1) // 2)
        embed = np.eye(rank)[ids]
        rho = embed.T @ (gram * (ref[:, None] == ref)) @ embed
        close(rho, np.eye(rank) / rank, "Schmidt weights at swap")
        split = sum(((ref >> (2 * i)) ^ (ref >> (2 * i + 1))) & 1 for i in range(r))
        cost = np.diag(gram).real @ split
        close(cost, (j % 2) / 2, "pair energy")
        costs.append(cost)
        if j < 2 * r:
            mask = (ref ^ copy) & (1 << j)
            ref, copy = ref ^ mask, copy ^ mask
    close(ref, 0, "blank reference")
    close(copy, code, "transferred register")
    # CNOT extension of each logical word by an identity on spare qubits.
    permute = (code[:, None] ^ (2 * double)[None, :]).ravel()
    inverse = np.argsort(permute)
    close(permute[inverse], np.arange(dim**2), "encoding permutation")
    for op in aux.reshape(-1, dim, dim):
        extended = np.kron(op, np.eye(dim))[inverse][:, inverse]
        close(extended[:, code], np.eye(dim**2)[:, code] @ op, "encoded pulse")

    length = 2 * r + d
    j = np.arange(1, length + 1)
    edge = np.sqrt(j * (length + 1 - j)) / length
    spectrum, basis = np.linalg.eigh(np.diag(edge, 1) + np.diag(edge, -1))
    close(max(abs(spectrum)), 1, "static norm")
    history = np.r_[energies[0] + np.array(costs), energies[1:]]
    for angle in (0.41, pi / 4, 1.24, pi / 2):
        amps = basis @ (np.exp(-1j * length * angle * spectrum) * basis[0])
        ideal = np.array(
            [
                sqrt(comb(length, k))
                * (-1j * np.sin(angle)) ** k
                * np.cos(angle) ** (length - k)
                for k in range(length + 1)
            ]
        )
        close(amps, ideal, "clock history amplitudes")
    close(amps[-1], (-1j) ** length, "transfer phase")
    close(abs(amps) ** 2 @ history, energies[-1], "unconditional final energy")


def direct(d, m):
    e, u, off = radial(d, m)
    estimates = predicted(d, m, e, u, off)
    p = words(d, m)
    aux = p.swapaxes(-1, -2)
    controls(aux)
    psi, targets = lift(p, u)
    residual = distance2(apply_h(psi, p), {k: e * v for k, v in psi.items()})
    close(sqrt(residual), 0, "full lift eigenstate")
    gram = sum(adj(v) @ v for v in psi.values())
    close(gram, np.eye(len(gram)) / len(gram), "transferred Schmidt weights")

    def beta(x, a):
        return {k: v for k, v in x.items() if k[0] >> a & 1}

    def vacuum(x, a):
        mask = ((1 << m) - 1) << (a * m)
        return {k: v for k, v in x.items() if not k[1] & mask}

    state, energies = psi, [e]
    for a, row in enumerate(aux):
        target = targets[a]
        initial = beta(psi, a)
        err = distance2(initial, pulse(target, a, row))
        mass = inner(initial, initial)
        close(inner(target, target), mass + err, "orthogonal extensions")
        require(err <= d / m * inner(target, target) + TOL, "forbidden extensions")
        for b in range(a):
            target = pulse(target, b, aux[b])
        after = pulse(state, a, row)
        close(sqrt(distance2(pulse(after, a, row), state)), 0, "reverse clock edge")
        branch = beta(after, a)
        vac = vacuum(branch, a)
        close(inner(branch, branch), mass, "beta probability")
        energy = inner(after, apply_h(after, p))
        observed = np.array(
            [inner(vac, vac), distance2(branch, target), energy - energies[-1]]
        )
        close(observed, estimates[a], ("pulse prediction", a))
        require(observed[1] <= 9 * d / (m - d) * mass + TOL, "actual vector bound")
        if a == 0:
            wrong = vacuum(beta(pulse(state, a, p[a]), a), a)
            require(abs(inner(wrong, wrong) - observed[0]) > 1e-4, "transpose control")
        if a == 1:
            reversed_pair = pulse(pulse(psi, 1, row), 0, aux[0])
            require(distance2(after, reversed_pair) > 1e-4, "order control")
        state = after
        energies.append(energy)
    clock(gram, aux, energies)
    print(
        f"d={d}, m={m}, explicit pulse gains", *(f"{x:.8f}" for x in np.diff(energies))
    )


def two_rows(m=40):
    """Within the theorem range, toggle both rows in the ordered Pauli gauge.

    Before its pulse a row is alpha-empty or beta-single. Afterwards the
    basis order is alpha-singles, beta-empty, beta-pairs i<j. Right multiplication
    crosses later occupied words. Left multiplication crosses earlier ones.
    """
    e, u, off = radial(2, m)
    estimates = predicted(2, m, e, u, off)
    i, j = np.triu_indices(m, 1)
    psi = np.full((m + 1, m + 1), u[2] / sqrt(m * (m - 1)))
    np.fill_diagonal(psi, 0)
    psi[0] = psi[:, 0] = u[1] / sqrt(2 * m)
    psi[0, 0] = u[0]

    def flip(v, signs):
        return np.vstack(
            (
                signs * v[0],
                (signs * v[1:]).sum(axis=0),
                signs[j] * v[i + 1] - signs[i] * v[j + 1],
            )
        ) / sqrt(m)

    def energy(v, signs):
        exchange = v[m + 1 :] * (signs[i] * v[j] - signs[j] * v[i])
        return (
            8 * ((v[:m] ** 2).sum() + 2 * (v[m + 1 :] ** 2).sum()) + 2 * exchange.sum()
        )

    after = flip(psi, 1 - 2 * np.eye(m + 1)[1:])
    plus = np.ones((m, 1))
    final = flip(after.T, plus).T
    close(np.linalg.norm(final), 1, "ordered gauge norm")
    singles = np.eye(m)
    occupied = np.vstack((singles, np.zeros(m), singles[i] + singles[j]))
    first = energy(after, plus)
    close(energy(final, plus), first, "later pulse preserves earlier energy")
    second = energy(final.T, 1 - 2 * occupied.T)
    close(np.array([first, second]) - e / 2, estimates[:, 2], "gauge gains")
    close(
        np.array([(final[m] ** 2).sum(), (final[:, m] ** 2).sum()]),
        estimates[:, 0],
        "gauge vacancies",
    )
    print(f"d=2, m={m}, ordered gauge gain {first + second - e:.8f}")


def large(m):
    d = m // 20
    r = (d + m + 1) // 2
    e, u, off = radial(d, m)
    estimates = predicted(d, m, e, u, off)
    gain = estimates[:, 2].sum()
    lower = d * (sqrt(m - d) - 4 - 3 * sqrt(d * m / (m - d)))
    require(gain >= lower > 0, "sustained gain")
    # At most two couplings and exactly 2m-3 incident comparisons at an
    # off-diagonal grid site. An active site has load 8+1.
    g = max(9, 2 + 6 * (2 * m - 3) / m)
    average = gain / (g * pi * (2 * r + d) / 2)
    print(
        f"d={d}, m={m}, E0={e:.6f}, gain={gain:.6f}, lower={lower:.6f}, "
        f"average/(g sqrt(m))={average / sqrt(m):.8f}"
    )


if __name__ == "__main__":
    trace_test()
    direct(2, 3)
    direct(2, 4)
    direct(3, 5)
    two_rows()
    for size in (200, 401, 1280, 2560):
        large(size)
