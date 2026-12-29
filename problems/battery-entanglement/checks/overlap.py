"""Three overlapping energy terms and a degree-three charger.

Run python3 -OB -Werror overlap.py with NumPy 2. Sites 0,1 | 2 | 3 are
exclusive, site 4 is shared, site 5 is outside and site 6 is auxiliary.
"""

from itertools import product
from math import ceil, e

import numpy as np

rng = np.random.default_rng(590243)
norm = np.linalg.norm
power = np.linalg.matrix_power
I = np.eye(2)
P = (I, np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]))
axes = [np.linalg.eigh(s)[1] for s in P[1:]]
X = ({0, 1, 4}, {2, 4}, {3, 4})
weights = np.array([0.41, 0.32, 0.27])
bits = np.arange(16)
index = np.arange(3)
degree = 3


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def close(a, b, name):
    err = np.max(np.abs(a - b))
    require(err < 2e-11, (name, err))
    return err


def adj(a):
    return a.conj().swapaxes(-2, -1)


def kron(*factors):
    a = np.array(1)
    for f in factors:
        a = np.kron(a, f)
    return a


def unit(d):
    a = rng.normal(size=d) + 1j * rng.normal(size=d)
    return a / norm(a)


def hermitian(d):
    a = unit((d, d))
    a = a + adj(a)
    return a / norm(a, 2)


def model():
    terms = []
    for sites in X:
        order = np.argsort(sorted(sites) + sorted(set(range(7)) - sites))
        a = kron(hermitian(2 ** len(sites)), np.eye(2 ** (7 - len(sites))))
        terms.append(
            a.reshape([2] * 14).transpose(*order, *(order + 7)).reshape(128, 128)
        )
    h = sum(w * t for w, t in zip(weights, terms))
    for i in index:
        t, u = terms[i], terms[(i + 1) % 3]
        require(norm(t @ u - u @ t) > 1, "commuting energy terms")
    ev, basis = np.linalg.eigh(h[::2, ::2])
    require(ev[2] - ev[0] > 1e-5, "extra ground states")
    ground = kron(basis[:, :2], I)
    close(h @ ground, ev[0] * ground, "ground support")
    supports = [set(), *({i} for i in range(6))]
    pairs = [(0, 1), (2, 3), (0, 4), (3, 5), (4, 5)]
    triples = [(0, 1, 5), (0, 2, 5), (1, 2, 3), (0, 1, 4)]
    triples += [(2, 3, 4), (1, 4, 5), (2, 4, 5)]
    supports.extend(map(set, pairs + triples))
    words = np.array(
        [
            kron(
                *(P[rng.integers(1, 4)] if i in s else I for i in range(6)),
                hermitian(2),
            )
            for s in supports
        ]
    )
    words /= norm(words.sum(axis=0), 2)
    hits = np.array([[len(s & x) for x in X] for s in supports])
    require(hits.max() == degree, "missing cubic power")
    require(
        norm(words.sum(axis=0) @ words.sum(axis=0) - np.eye(128)) > 0.5, "scalar square"
    )
    return terms, h - ev[0] * np.eye(128), ground, words, hits


def rule(w, d):
    """Compress the circle integral to d+1 nodes for analytic polynomials.

    The FFT weights below integrate monomials. They are not probabilities.
    Check each moment against the actual Poisson density independently.
    """
    p = w / 4
    r = (1 - p) / (1 + p)
    angle = np.arange(512) * 2 * np.pi / 512
    law = ((1 - r * r) / (1 - 2 * r * np.cos(angle) + r * r) - p) / 512
    require(law.min() >= -1e-14, "negative mass")
    z = np.exp(2j * np.pi * np.arange(d + 1) / (d + 1)) / r
    weights = np.fft.fft(np.r_[1 - p, r ** np.arange(1, d + 1)], norm="forward")
    for k in range(d + 1):
        target = 1 - p if k == 0 else 1
        close(law @ (np.exp(1j * angle) / r) ** k, target, "Poisson moment")
        close(weights @ z**k, target, "quadrature moment")
    return [(0, p), *zip(z, weights)]


def selectors(terms, gap, ground, words, hits):
    """Test every nonzero selection pattern and every power through three."""
    v = words.sum(axis=0)
    sx = []
    for x, counts in zip(X, hits.T):
        s = v.copy()
        for i in x:
            flips = [kron(np.eye(2**i), p, np.eye(2 ** (6 - i))) for p in P]
            s = sum(f @ s @ f for f in flips) / 4
        close(s, words[counts == 0].sum(axis=0), "normalized partial trace")
        sx.append(s)

    probes = np.column_stack([ground, unit((128, 4)), kron(unit(64), unit(2))])
    rules = [rule(w, 4 * len(x)) for w, x in zip(weights, X)]
    average = np.zeros((4, *probes.shape), complex)
    wrong = np.zeros_like(average)
    products = [(words @ t).reshape(len(hits), -1) for t in terms]

    def integrate(draw, law, flags, target):
        def coefficients(eps):
            sites = np.where(flags, eps, draw)
            return (sites[:, None, :] ** hits).prod(axis=2)

        base = coefficients(0)
        w = (base @ words.reshape(len(hits), -1)).reshape(-1, 128, 128)
        j = sum(
            (coefficients(np.eye(3)[i]) - base) @ products[i]
            for i in np.flatnonzero(flags)
        ).reshape(-1, 128, 128)
        action = probes
        for ell in range(4):
            target[ell] += 4 * np.einsum("k,kij->ij", law, j @ action)
            if ell < 3:
                action = w @ action

    for flags in product((0, 1), repeat=3):
        if not any(flags):
            continue
        branches = [r[:1] if f else r[1:] for r, f in zip(rules, flags)]
        grid = np.array(list(product(*branches)))
        z, law = grid[:, :, 0], grid[:, :, 1].prod(axis=1)
        integrate(z, law, flags, average)
        integrate(abs(z[:1]), law.sum(keepdims=True), flags, wrong)
    exact = np.array(
        [
            sum(
                weight * (v - s) @ t @ power(s, ell) @ probes
                for weight, s, t in zip(weights, sx, terms)
            )
            for ell in range(4)
        ]
    )
    err = close(average, exact, "selector")
    require(norm(wrong - exact) > 0.01, "discarded phases")
    for j in (1, 2):
        m = power(v, j)
        delta = [m - power(s, j) for s in sx]
        first = sum(w * d @ t @ d for w, d, t in zip(weights, delta, terms))

        def telescope(n, k):
            return sum(power(v, r) @ average[n - 1 - r + k, :, :4] for r in range(n))

        b = adj(ground) @ (
            first @ ground / 2 + telescope(j, j) - telescope(2 * j, 0) / 2
        )
        a = adj(ground) @ m @ gap @ m @ ground
        close(a, b + adj(b), "energy splitting")
        require(norm(b - adj(b)) > 1e-5, "orientation not exercised")
        gibbs(a, b)
    print(
        f"Selector error {err:.3g} on {probes.shape[1]} columns, both energy splittings passed"
    )


def gibbs(a, b):
    """Check the entropy lemma on a full-rank separable ground comparison."""
    sigma = np.eye(4, dtype=complex) / 40
    for _ in range(3):
        v = kron(unit(2), unit(2))
        sigma += 0.3 * np.outer(v, v.conj())
    x, u = np.linalg.eigh(sigma)
    root = (u * np.sqrt(x)) @ adj(u)
    delta = 0.17
    d = b * delta / (2 * norm(b @ root))
    p = d + adj(d)
    close(p, a * delta / (2 * norm(b @ root)), "positive observable")
    require(np.linalg.eigvalsh(p)[0] > -1e-12 and norm(p, 2) <= 1, "contraction")
    require(norm(sigma @ p - p @ sigma) > 1e-5, "commuting comparison")
    require(np.trace(root @ p @ root @ p).real <= delta**1.5, "midpoint")
    s = -np.log(delta) / 2
    logz = np.logaddexp.reduce(np.linalg.eigvalsh((u * np.log(x)) @ adj(u) + s * p))
    require(0 < logz <= 3 * s * delta, "log partition function")


def chain(p, b, f, groups):
    """Check detailed balance and exponential moments by tilted transitions."""
    mass = np.r_[p, np.ones(16) / 16] / 2
    prob = norm(b, axis=2) ** 2
    m = max(3, ceil(16 * prob.sum(axis=0).max()))
    jumps = []
    for mask, row in zip(groups, prob):
        same = ((bits[:, None] ^ bits) & (15 ^ mask)) == 0
        flow = (p / (same @ p))[:, None] * same * row / (2 * m)
        jumps.append(
            np.block([[np.zeros_like(flow), flow], [flow.T, np.zeros_like(flow)]])
            / mass[:, None]
        )
    walk = sum(jumps)
    hold = 1 - walk.sum(axis=1)
    require(min(hold) >= -1e-12, "holding probability")
    walk += np.diag(hold)
    close(mass @ walk, mass, "stationarity")
    score = np.einsum("isk,isl->skl", b, f)
    close(
        mass[16:] @ (16 * norm(score, axis=(1, 2)) ** 2),
        norm(score) ** 2 / 2,
        "path objective",
    )
    for i, jump in enumerate(jumps):
        close(mass[:, None] * jump, jump.T * mass, "detailed balance")
        rate = jump.sum(axis=1)
        require(rate[:16].max() <= 1 / m + 1e-12, "forward rate")
        close(rate[16:], 16 * prob[i] / m, "reverse rate")
        reverse = jump.copy()
        reverse[:16] = 0

        def moment(transition):
            return (mass @ power(transition, m)).sum()

        plus = moment(walk + (e - 1) * (jump - reverse))
        minus = moment(walk + (e - 1) * reverse)
        close(plus, minus, "reversal")
        require(plus <= np.exp(e - 1), "jump moment")
        r = (1 - 1 / e) * reverse.sum(axis=1)
        require(
            moment(np.exp(r[:, None]) * (walk - (1 - 1 / e) * reverse)) <= 1 + 1e-12,
            "compensator",
        )
        require(
            moment(np.exp(r[:, None] / 2) * walk) <= np.exp((e - 1) / 2),
            "occupation moment",
        )


def menus(terms, words, hits):
    """All selected, all 3^4 bases, all 2^4 flips and arbitrary shared states."""
    active = np.array(
        [
            words[(hits[:, i] > 0) & ((hits > 0).sum(axis=1) == 1)].sum(axis=0)
            for i in index
        ]
    )
    labels = (12, 2, 1)
    signs = np.array(list(product((-1, 1), repeat=3)))
    signed = max(norm(sum(s * t for s, t in zip(row, active)), 2) for row in signs)
    v, a = unit(32), unit(4)
    transformed = np.array([op[::4, ::4] @ v for op in terms])
    state = kron(v, a)
    values = np.zeros((4, 128), complex)
    nodes = np.linspace(-1 / 3, 1 / 3, 4)
    flip = (1 - 3 * nodes[:, None]) / 2
    count = np.array([int(s).bit_count() for s in bits])
    law = flip**count * (1 - flip) ** (4 - count) / 81
    close(law.sum(axis=1), 1 / 81, "flip distribution")
    project = kron(np.eye(32), a[:, None])
    images = (active @ project).reshape(3, 16, 2, 4, 16, 2)
    for step, basis in enumerate(product(axes, repeat=4)):
        u = kron(*basis)
        p = norm(adj(u) @ v.reshape(16, 2), axis=1) ** 2
        b = adj(u) @ transformed.reshape(3, 16, 2)
        for mask, x in zip(labels, b):
            same = ((bits[:, None] ^ bits) & (15 ^ mask)) == 0
            require(
                max(same @ (norm(x, axis=1) ** 2 - p)) <= 2e-12,
                "conditional domination",
            )
        blocks = np.einsum("ts,itkalb,ls->iskab", u.conj(), images, u, optimize=True)
        f = blocks[:, :, 0, :, 0]
        close(blocks, np.einsum("isa,kl->iskal", f, I), "shared identity")
        for mask, y in zip(labels, f):
            close(y, y[bits & mask], "exclusive dependence")
        signed_values = np.einsum("ri,isa->rsa", signs, f)
        bound = norm(signed_values, axis=2).max()
        require(bound <= signed + 1e-12, "joint sign and label bound")
        if step == 0:
            chain(p, b, f, labels)
        permuted = f[:, bits[:, None] ^ bits]
        score = np.einsum("isk,itsa->tska", b, permuted)
        require(norm(score.reshape(16, -1), axis=1).max() <= 32 * bound, "menu bound")
        values += law @ np.einsum("rs,tska->trka", u, score).reshape(16, -1)
    direct = sum(f @ t for f, t in zip(active, terms))
    coefficients = np.linalg.solve(np.vander(nodes), values)
    err = close(coefficients.sum(axis=0), direct @ state, "exclusive interpolation")
    require(norm(coefficients[1]) > 1e-4, "missing private quadratic terms")
    require(
        norm(sum(t @ f for f, t in zip(active, terms)) @ state - direct @ state) > 1e-3,
        "order control",
    )
    print(
        f"1,296 dephasing branches, action error {err:.3g}, stationary moments passed"
    )


def outside(terms, words, hits):
    """A complex sample with two selected terms. Sites 3 and 5 remain outside."""
    scale = (((4 + weights[2]) / (4 - weights[2])) * np.exp(0.8j)) ** hits[:, 2]

    def substitute(i, j):
        return (
            (scale * i ** hits[:, 0] * j ** hits[:, 1]) @ words.reshape(len(hits), -1)
        ).reshape(128, 128)

    w = substitute(0, 0)
    j = (substitute(1, 0) - w) @ terms[0] + (substitute(0, 1) - w) @ terms[1]
    action = j @ w @ w
    require(norm(w - adj(w)) > 0.01, "missing complex weights")
    order = (0, 1, 2, 4, 3, 5, 6)
    perm = np.arange(128).reshape([2] * 7).transpose(order).ravel()
    action = action[np.ix_(perm, perm)]
    w = w[np.ix_(perm, perm)]
    close(w, kron(np.eye(16), w[:8, :8]), "outside action")
    b, a = unit((16, 4)), unit(2)
    require(np.linalg.matrix_rank(b) == 4, "missing outside correlations")
    values = np.zeros(3)
    for left, right in product(axes, repeat=2):
        u = kron(left, right)
        conditional = b @ u.conj()
        for s, t in product(range(4), repeat=2):
            state = kron(conditional[:, s], u[:, t], a)
            score = norm(action @ state) ** 2
            values += np.array([int(t == 3 - s), 1 / 4, int(s == t)]) * score / 9
    err = close(
        3 * values[0] - 8 * values[1] + 6 * values[2],
        norm(action @ kron(b.ravel(), a)) ** 2,
        "outside extrapolation",
    )
    require(
        abs(values[0] - 2 * values[1] + values[2]) > 1e-9,
        "missing outside quadratic term",
    )
    print(f"144 outside outcomes, squared action error {err:.3g}")


if __name__ == "__main__":
    t, h, g, v, c = model()
    selectors(t, h, g, v, c)
    menus(t, v, c)
    outside(t, v, c)
