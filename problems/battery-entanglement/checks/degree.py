"""Complex selectors and simultaneous site replacement for degree two and three.

Run with python3 -OB -Werror checks/degree.py and NumPy 2. The registers are
three battery qubits, one auxiliary qubit and four private copy qubits.
"""

from itertools import product
from math import prod

import numpy as np

# isort: split
from gibbs import quadrature, require
from time_power import I, P, adj, bits, kron, norm, op, require_close, spin, unit

PAULI = (I, *P)
AXES = [[spin(4, i, p) for p in P] for i in range(3)]
WEIGHTS = np.array([0.56, 0.44])


def comm(a, b):
    return a @ b - b @ a


def depolarize(a, sites, y=0):
    """Use unitary conjugations, independently of the Pauli expansion of V."""
    for i in sites:
        average = (a + sum(s @ a @ s for s in AXES[i])) / 4
        a = average + y * (a - average)
    return a


def exchange(a, sites, copy):
    """Independently swap whole registers in the computational basis."""
    order = np.arange(256).reshape([2] * 8)
    for i, j in zip(sites, copy, strict=True):
        order = order.swapaxes(i, j)
    return kron(a, unit(16))[np.ix_(order.ravel(), order.ravel())]


def route(a, slots):
    """Assign the three letters to their destinations, keeping the auxiliary."""
    used = [*slots, 3]
    order = np.argsort(used + [i for i in range(8) if i not in used])
    lifted = kron(a, unit(16)).reshape([2] * 16)
    return lifted.transpose(*order, *(order + 8)).reshape(256, 256)


def substitution(words, supports, copies, selected):
    """Return the destination of each site and all scalar word multipliers."""
    slots = list(range(3))
    hits = [[j for j, x in enumerate(supports) if i in x] for i in slots]
    chosen = [[j for j in js if selected[j]] for js in hits]
    for i, labels in enumerate(chosen):
        if len(labels) == 1:
            j = labels[0]
            slots[i] = copies[j][supports[j].index(i)]

    def evaluate(z, eps):
        shape = np.broadcast_shapes(z.shape, eps.shape)[:-1]
        factors = np.ones((*shape, len(words)), complex)
        for i, labels in enumerate(chosen):
            scale = prod(z[..., j] for j in hits[i] if not selected[j])
            if labels:
                scale = scale * eps[..., labels[0]] if len(labels) == 1 else 0
            factors[..., words[:, i] != 0] *= np.asarray(scale)[..., None]
        return factors

    return slots, evaluate


def gram(blocks):
    stacked = blocks.reshape(-1, 16)
    return adj(stacked) @ stacked


def expand(factors, basis):
    matrices = factors @ basis.reshape(len(basis), -1)
    return matrices.reshape(*factors.shape[:-1], 16, 16)


def complex_scaling(q, supports, copies, words, basis):
    """Recover a draw with no selections by interpolating real qubit channels."""
    z = (4 + WEIGHTS) / (4 - WEIGHTS) * np.exp(1j * np.array([0.7, -1.9]))
    sites = np.array([prod(t for x, t in zip(supports, z) if i in x) for i in range(3)])
    require(max(abs(sites)) <= 5 / 3, "site load")
    _, evaluate = substitution(words, supports, copies, (0, 0))
    target = expand(evaluate(z, np.zeros(2)), basis)

    # On the unit circle these multipliers are real. At t = 3 + sqrt(8),
    # cos(theta) = (t + 1/t)/2 and sin(theta) = (t - 1/t)/(2i) give the
    # desired complex multipliers. The Laurent powers run from -q to q.
    samples = []
    for theta in 2 * np.pi * np.arange(2 * q + 1) / (2 * q + 1):
        real = (sites.real - 1 / 3) * np.cos(theta) / 3
        params = 1 / 3 + real - sites.imag * np.sin(theta) / np.sqrt(8)
        v = basis.sum(axis=0)
        for i, y in enumerate(params):
            require(-1 / 3 <= y <= 1, "channel interval")
            v = depolarize(v, [i], y)
        require(op(v) <= 1 + 1e-12, "channel contraction")
        samples.append(v)
    coeff = np.fft.fft(samples, axis=0, norm="forward")
    xi = 3 + np.sqrt(8)
    require_close(sum(xi**j * coeff[j] for j in range(-q, q + 1)), target, 1e-11)


def phase_checks(q, basis, selected, evaluate, z):
    """Extract pure powers by Fourier projection and by Bernoulli averaging."""
    roots = np.exp(2j * np.pi * np.arange(q + 1) / (q + 1))
    phases = np.array(list(product(roots, repeat=2))).reshape(q + 1, q + 1, 2)
    table = evaluate(z, phases)
    coeff = np.fft.fft2(table, axes=(0, 1), norm="forward")
    pure = evaluate(z, np.eye(2)) - evaluate(z, np.zeros(2))
    require_close(pure[0], coeff[1:, 0].sum(axis=0))
    require_close(pure[1], coeff[0, 1:].sum(axis=0))
    if selected == (1, 0):
        require(norm(coeff[q, 0]) > 0.5, "highest pure power missing")
    if q == 2 and all(selected):
        require(norm(coeff[1, 1]) > 0.5, "mixed phases must occur")

    # The mean on the four corners gives P(1/2). P has degree at most two
    # in the common success probability, even for cubic powers of a phase.
    corners = evaluate(z, np.array(bits(2)))
    linear = 4 * corners.mean(axis=0) - 3 * corners[0] - corners[-1]
    require_close(linear, pure.sum(axis=0))
    values = expand(table, basis)
    js = expand(pure, basis)
    slack = q * gram(values) / (q + 1) ** 2 - gram(js)
    require(np.linalg.eigvalsh(slack)[0] > -1e-11, "phase square bound")


def selector(q, supports, copies, words, basis, active, private):
    """Integrate every selection pattern with a nonzero pure coefficient."""
    complex_scaling(q, supports, copies, words, basis)
    rules = [quadrature(w) for w in WEIGHTS]
    original = np.zeros_like(active)
    replaced = np.zeros_like(private)
    second = np.zeros_like(active)
    private_second = np.zeros_like(private[0])
    magnitudes = np.zeros_like(active)
    for selected in ((1, 0), (0, 1), (1, 1)):
        slots, evaluate = substitution(words, supports, copies, selected)
        subsets = [
            rule[:1] if flag else rule[1:] for rule, flag in zip(rules, selected)
        ]
        grid = np.array(list(product(*subsets)))
        z = grid[:, :, 0]
        prob = grid[:, :, 1].real.prod(axis=1)
        phase_checks(q, basis, selected, evaluate, z[len(z) // 5])
        for j, eps in enumerate(np.eye(2)):
            pure = evaluate(z, eps) - evaluate(z, np.zeros(2))
            if not selected[j]:
                require_close(pure)
                continue
            js = expand(pure, basis)
            mean = expand(prob @ pure, basis)
            original[j] += mean
            replaced[j] += route(mean, slots)
            square = np.einsum("a,aki,akj->ij", prob, js.conj(), js, optimize=True)
            second[j] += square
            private_second += route(square, slots)
            wrong = evaluate(abs(z), eps) - evaluate(abs(z), np.zeros(2))
            magnitudes[j] += expand(prob @ wrong, basis)

    mass = WEIGHTS[:, None, None] / 4
    require_close(original / mass, active, 1e-11)
    require_close(replaced / mass, private, 1e-11)
    slack = second / mass - active @ active
    require(np.linalg.eigvalsh(slack).min() > -1e-11, "conditional Jensen")
    slack = private_second - (mass * (private @ private)).sum(axis=0)
    require(np.linalg.eigvalsh(slack)[0] > -1e-11, "simultaneous private squares")
    require(norm(magnitudes / mass - active) > 0.05, "phase cancellation control")
    return max(
        np.max(abs(original / mass - active)), np.max(abs(replaced / mass - private))
    )


def bandwidth(active, terms, private, copied_terms):
    def weighted(blocks):
        return np.einsum("k,kij->ij", WEIGHTS, blocks)

    w = weighted(private)
    d = copied_terms.sum(axis=0)
    current = comm(w, d)
    require_close(current, weighted(comm(private, copied_terms)))
    energies, u = np.linalg.eigh(d)
    far = abs(energies[:, None] - energies) > 2 + 1e-10
    require(np.any(far), "need spectral gaps above two")
    require_close((adj(u) @ w @ u)[far])
    ratio = op(current) / op(w)
    require(0.1 < ratio <= 2 + 1e-11, "band-limited commutator")
    # On the original battery the two extra cross commutators survive.
    wrong = comm(weighted(active), terms.sum(axis=0))
    require(op(wrong - weighted(comm(active, terms))) > 0.05, "shared site control")
    return ratio


def endpoint():
    """Two labels on the same edge attain the factor two on private copies."""
    x, y, z = P
    active = np.array([kron(x, z), kron(x, z)])
    terms = np.array([kron(y, z), kron(z, z)])

    def lift(blocks):
        return np.array([kron(blocks[0], unit(4)), kron(unit(4), blocks[1])])

    require_close(bandwidth(active, terms, lift(active), lift(terms)), 2)


def tensor_rows(left, right):
    return (left[:, :, None] * right[:, None, :]).reshape(len(left), -1)


def product_rays(rays):
    result = np.ones((len(rays), 1), complex)
    for qubit in rays.transpose(1, 0, 2):
        result = tensor_rows(result, qubit)
    return result


def word(c, h, r, ell):
    return np.linalg.matrix_power(c, r) @ comm(c, h) @ np.linalg.matrix_power(c, ell)


def measurement(q, supports, b, a, v, terms, swapped, copied_terms):
    """Replay the same outcomes and independent sign flips for both terms."""
    rays = np.vstack([np.linalg.eigh(p)[1].T for p in P])
    indices = np.repeat(np.array(list(product(range(6), repeat=3))), 8, axis=0)
    flips = np.tile(bits(3), (6**3, 1))
    measured = rays[indices]
    prob = abs(product_rays(measured).conj() @ b) ** 2 / 27
    prepared = product_rays(rays[indices ^ flips])
    states = tensor_rows(prepared, a[None, :])
    outside = []
    for x in supports:
        rest = tuple(i for i in range(3) if i not in x)
        outside.append(rest)
        matrix = b.reshape(2, 2, 2).transpose(x + rest).reshape(2 ** len(x), -1)
        conditional = product_rays(measured[:, rest]).conj() @ matrix.T
        lengths = norm(conditional, axis=1)
        require(min(lengths) > 1e-10, "null conditioning branch")
        states = tensor_rows(states, conditional / lengths[:, None])
    require_close(norm(states, axis=1), 1)

    rho = np.outer(kron(b, a), kron(b, a).conj())
    for r, ell in ((0, 0), (1, 0), (1, 2)):
        replay = sum(
            w * word(c, h, r, ell) for w, c, h in zip(WEIGHTS, swapped, copied_terms)
        )
        values = np.sum(states.conj() * (states @ replay.T), axis=1)
        direct = [w * word(v, h, r, ell) for w, h in zip(WEIGHTS, terms)]
        expected = []
        for y in (-1 / 3, 0, 1 / 3):
            flip = (1 - 3 * y) / 2
            law = prob * np.prod(np.where(flips, flip, 1 - flip), axis=1)
            require_close(law.sum(), 1)
            target = sum(
                np.trace(depolarize(rho, rest, y) @ f)
                for rest, f in zip(outside, direct)
            )
            require_close(law @ values, target, 1e-11)
            expected.append(target)
        if r == ell == 0:
            # Already the bare commutator can leave q-1 outside letters.
            require(abs(np.diff(expected, n=q - 1)[0]) > 1e-5, "outside degree control")


def check(q, supports):
    rng = np.random.default_rng(76109 + q)

    def hermitian(d):
        m = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        return m + adj(m)

    words = np.array(
        [s for s in product(range(4), repeat=3) if np.count_nonzero(s) <= q]
    )
    auxiliary = np.array([hermitian(2) for _ in words])
    require(op(comm(auxiliary[0], auxiliary[-1])) > 0.1, "auxiliary commutator")
    basis = np.array(
        [kron(*(PAULI[p] for p in s), a) for s, a in zip(words, auxiliary)]
    )
    basis /= op(basis.sum(axis=0))
    v = basis.sum(axis=0)
    require(op(v @ v - unit(16)) > 0.1, "nonscalar charger square")
    copies = (tuple(range(4, 4 + q)), tuple(range(4 + q, 8)))
    active = np.array([v - depolarize(v, x) for x in supports])
    terms = []
    for x in supports:
        h = hermitian(2 ** len(x))
        terms.append(kron(unit(2 ** min(x)), h / op(h), unit(2 ** (2 - max(x)))))
    h = sum(w * t for w, t in zip(WEIGHTS, terms))
    b = np.linalg.eigh(h)[1][:, 0]
    require(
        np.linalg.svd(b.reshape(2, 4), compute_uv=False)[1] > 0.01,
        "battery entanglement",
    )
    a = np.array([1, 2j]) / np.sqrt(5)
    terms = np.array([kron(t, I) for t in terms])
    require(op(comm(*terms)) > 0.1, "overlapping interactions")

    def lift(blocks):
        return np.array(
            [exchange(t, x, c) for t, x, c in zip(blocks, supports, copies)]
        )

    private, copied_terms = lift(active), lift(terms)
    swapped = lift([v, v])
    require_close(swapped, np.kron(v - active, unit(16)) + private)
    residual = selector(q, supports, copies, words, basis, active, private)
    ratio = bandwidth(active, terms, private, copied_terms)
    measurement(q, supports, b, a, v, terms, swapped, copied_terms)
    print(
        f"q={q}, {len(words)} words, selector residual {residual:.2g}, commutator ratio {ratio:.6g}, conditional replay OK"
    )


if __name__ == "__main__":
    endpoint()
    check(2, ((0, 1), (1, 2)))
    check(3, ((0, 1, 2), (1,)))
