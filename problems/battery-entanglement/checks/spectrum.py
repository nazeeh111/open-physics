"""Finite pure-state power at a prescribed Schmidt spectrum.

Build K before squaring or selecting chiralities. Compare the resulting
ground blocks with the spinor bounds and with actual paired product orbits.
"""

from functools import reduce
from itertools import product

import numpy as np
from clifford import bound, close
from states import majoranas


def ceiling(a, t):
    """a is padded to even length. t contains decreasing Schmidt amplitudes."""
    b = a.reshape(-1, 2).sum(axis=1)
    if len(t) == 1:
        return 1.0
    if len(t) == 2:
        return b @ b + 4 * b.prod() * t.prod()
    if len(t) == 4:
        x, y, z, u = t
        return b @ b + 4 * (
            b[0] * b[1] * (x * y + z * u)
            + b[0] * b[2] * (x * z + y * u)
            + b[1] * b[2] * (x * u + y * z)
        )
    total, reverse = t.sum() ** 2, t @ t[::-1]
    split = (t[:4].sum() - t[4:].sum()) ** 2
    x, y = b[0], b[-1]
    return (
        (x - y) ** 2
        + x * (x + y) * total
        + 2 * x * y * (1 - reverse)
        + x * (x - y) * split
    )


def rectangles(a, skew, terms, target):
    """Measure losses directly from the spinor traces, including zero diagonal."""
    i, j = np.triu_indices(6, 1)
    loss = np.zeros((6, 6))
    loss[i, j] = loss[j, i] = (1 - terms) / 8
    gram = skew @ skew.T
    d = gram.diagonal()
    close(loss[i, j], d[i] + d[j] - 2 * skew[i, j] ** 2, "bivector losses")

    def prefix(x):
        return x.cumsum(axis=0).cumsum(axis=1)

    # Subtract 2 d_i on each diagonal point of the rectangle.
    costs = prefix(loss)
    p = np.arange(1, 7)[:, None]
    q = p.T
    s = d.cumsum()
    raw = q * s[:, None] + p * s - 2 * prefix(skew**2)
    close(costs, raw - 2 * s[np.minimum(p, q) - 1], "rectangle diagonal")
    lam = np.linalg.eigvalsh(gram)
    close(lam[::2], lam[1::2], "skew singular pairs")
    bound(lam.cumsum(), s, "partial traces")
    for k in (3, 5):
        sub = skew[:k, :k]
        alpha = np.linalg.eigvalsh(gram[:k, :k])
        beta = np.linalg.eigvalsh(sub @ sub.T)
        bound(lam[:k], alpha, "compression")
        bound(beta, alpha, "compressed skew square")
        close(beta[0], 0, "odd null vector")
        close(beta[1::2], beta[2::2], "odd pairs")
        bound(2 * alpha[::2].sum(), 2 * s[k - 1] - beta.sum(), "odd square")
        if k == 3:
            rows = loss[:3, :3].sum(axis=1)
            bound(alpha.sum() - beta[-1], rows, "three-column rows")
            bound(lam[0] + lam[2], alpha.sum() - beta[-1], "three-column bound")

    # Consecutive canonical pairs, smallest first, must minimize all 36
    # rectangles simultaneously. Recombine them with the threshold weights.
    canonical = lam[:, None] + lam
    canonical[(p - 1) // 2 == (q - 1) // 2] = 0
    best = prefix(canonical)
    bound(best, costs, "simultaneous rectangle minima")
    delta = -np.diff(a, append=0)
    close(delta @ costs @ delta, a @ loss @ a, "threshold expansion")
    close(1 - 8 * delta @ best @ delta, target, "canonical matchings")


def eight_axes(a, t, root, biv, real_structure, coeff, value):
    # U conjugation fixes the Majoranas. On bivectors it reverses the sign.
    conjugate = real_structure @ root.conj() @ real_structure.T
    part = np.einsum("i,ijk->jk", coeff, biv)
    close(part, (root - conjugate) / 2, "imaginary skew projection")
    scalar = t.sum() ** 2 / 8
    degree_two = 8 * (coeff @ coeff)
    bound(degree_two, (1 - t @ t[::-1]) / 2, "reversed spectrum")
    i, j = np.triu_indices(8, 1)
    c, d, e = a[0], a[-2], a[-1]
    commuting = np.linalg.norm((root + biv[-1] @ root @ biv[-1]) / 2) ** 2
    predicted = (
        (d - e) ** 2
        + (1 - (2 * c - d - e) ** 2) * scalar
        + 8 * c * (d + e) * degree_two
        + 4 * (c - d) * (c - e) * commuting
    )
    for k in (6, 7):
        mask = (i == k) | (j == k)
        v = 8 * (coeff[mask] @ coeff[mask])
        bound(v, (t[:4].sum() - t[4:].sum()) ** 2 / 8, "seven directions")
        predicted += 16 * c * (c - a[k]) * v
    close(value, predicted, "scalar, degree two and degree four")


def local(a, t, u, biv, real_structure):
    root = (u * t) @ u.conj().T
    i, j = np.triu_indices(len(a), 1)
    terms = np.trace(root @ biv @ root @ biv, axis1=1, axis2=2)
    close(terms.imag, 0, "real polar factors")
    terms = terms.real
    weights = 2 * a[i] * a[j]
    value = a @ a + weights @ terms
    commutators = root @ biv - biv @ root
    skew_information = np.linalg.norm(commutators, axis=(1, 2)) ** 2 / 2
    close(value, 1 - weights @ skew_information, "Wigner–Yanase deficit")
    target = ceiling(a, t)
    if len(t) == 2:
        pure = a @ a + weights @ abs(u[:, 0].conj() @ biv @ u[:, 0]) ** 2
        bound(pure, ceiling(a, np.array([1.0, 0.0])), "Pauli product")
        close(value, pure + 2 * t.prod() * (1 - pure), "Pauli interpolation")
    if len(t) >= 4:
        coeff = np.trace(root @ biv, axis1=1, axis2=2).real / len(t)
        if len(t) == 4:
            skew = np.zeros((6, 6))
            skew[i, j], skew[j, i] = coeff, -coeff
            rectangles(a, skew, terms, target)
        else:
            eight_axes(a, t, root, biv, real_structure, coeff, value)
    bound(value, target, "spinor ceiling")
    return terms, value


def branch(a, x, block, left, right):
    u, t, vh = np.linalg.svd(x)
    first, ul = local(a, t, u, *left)
    second, ur = local(a, t, vh.conj().T, *right)
    corr = np.trace(x.conj().T @ left[0] @ x @ right[0], axis1=1, axis2=2)
    bound(abs(corr) ** 2, first * second, "polar Cauchy")
    i, k = np.triu_indices(len(a), 1)
    w = np.vdot(x, block @ x.ravel())
    close(w, a @ a - 2 * (a[i] * a[k]) @ corr, "signed bivectors")
    bound(w.real, (ul + ur) / 2, "two-sided bound")
    return t


def entropy(p):
    positive = p[p > 0]
    return -positive @ np.log2(positive)


def coherent(a, w, sectors, x):
    # A local spectator records the left parity, so both parities can be
    # ground sectors at once. Its isometry leaves the Schmidt law unchanged.
    x = x / np.linalg.norm(x)
    p = np.linalg.svd(x, compute_uv=False) ** 2
    average = np.zeros(len(p) // 2)
    total = upper = 0.0
    for rows, cols in product(sectors, repeat=2):
        y = x[np.ix_(rows, cols)]
        t = np.linalg.svd(y, compute_uv=False)
        prob = t @ t
        maximum = prob * ceiling(a, t / np.sqrt(prob))
        padded = np.zeros_like(x)
        padded[np.ix_(rows, cols)] = y
        value = np.vdot(padded, w @ padded.ravel()).real
        bound(value, maximum, "branch power")
        total += value
        upper += maximum
        average += t**2
    close(total, np.vdot(x, w @ x.ravel()), "coherences preserve mean power")
    close(average.sum(), 1, "branch normalization")
    bound(p.cumsum()[: len(average)], average.cumsum(), "Ky Fan sums")
    bound(entropy(average), entropy(p), "entropy of averaged spectrum")
    bound(upper, ceiling(a, np.sqrt(average)), "concavity on sorted laws")


def paired(g, seed):
    # Start with opposite eigenvalues of each local pair. Use the actual
    # S_i actions, including their complex phases, to generate the basis.
    n = len(g[0])
    x = np.zeros((n, n), complex)
    x[seed, n - 1 - seed] = 1
    labels = [(), (0, 1), (0, 2), (1, 2)][: n // 2]
    if n == 16:
        labels += [tuple(sorted(set(range(4)) - set(s))) for s in labels[::-1]]
    orbit = []
    for s in labels:
        y = x
        for k in s:
            y = g[2 * k] @ y @ g[2 * k].T
        orbit.append(y.ravel())
    return np.stack(orbit, axis=1)


def trial(a, rng):
    m = len(a)
    a = np.pad(a / a.sum(), (0, m % 2))
    g = np.array(majoranas(len(a)))
    n = len(g[0])
    d = n // 2
    k = sum(weight * np.kron(h, h) for weight, h in zip(a, g, strict=True))
    w = k @ k
    parity = np.array([i.bit_count() % 2 for i in range(n)])
    sectors = [np.flatnonzero(parity == p) for p in range(2)]
    # Either sign of local parity may serve as the battery involution.
    energy = np.diag(2 * parity - 1)
    close(energy @ g + g @ energy, 0, "every generator exchanges energies")
    i, j = np.triu_indices(len(a), 1)
    biv = 1j * g[i] @ g[j]
    real = reduce(np.matmul, g[1::2])
    if n == 16:
        close(real @ g.conj() @ real.T, g, "real structure")
        close(real @ real.conj(), np.eye(n), "antiunitary square")
        special = biv[j == 7]
        products = special[:, None] @ special
        close(
            products + products.swapaxes(0, 1),
            2 * np.eye(7)[:, :, None, None] * np.eye(n),
            "seven Clifford directions",
        )
    signs = np.array(list(product((1, -1), repeat=len(a))))
    spectra = [np.eye(d)[0], np.ones(d), np.arange(d, 0, -1)]
    if d >= 4:
        spectra.append(np.array([2, 1, 1] + [0] * (d - 3)))
    spectra += [np.sort(rng.exponential(size=d))[::-1] for _ in range(4)]
    spectra = [t / np.linalg.norm(t) for t in spectra]

    def random_matrix(size):
        return rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))

    for p, q in product(range(2), repeat=2):
        rows, cols = sectors[p], sectors[q]
        indices = (n * rows[:, None] + cols).ravel()
        block = w[np.ix_(indices, indices)]
        # The product of all signs is fixed by both chiralities. Identify
        # sign patterns modulo global reversal, including a padded zero.
        allowed = (signs.prod(axis=1) == (-1) ** (len(a) // 2 + p + q)) & (
            signs[:, 0] == 1
        )
        close(np.linalg.eigvalsh(block), np.sort((signs[allowed] @ a) ** 2), "W block")
        left = biv[:, rows][:, :, rows], real[np.ix_(rows, rows)]
        right = biv[:, cols][:, :, cols].transpose(0, 2, 1), real[np.ix_(cols, cols)]
        for t in spectra:
            u, v = (np.linalg.qr(random_matrix(d))[0] for _ in range(2))
            branch(a, (u * t) @ v.conj().T, block, left, right)
        if q == (p + len(a) // 2) % 2:
            basis = paired(g, rows[0])[indices]
            close(basis.conj().T @ basis, np.eye(d), "orthogonal product orbit")
            for t in spectra:
                x = (basis @ t).reshape(d, d)
                close(
                    branch(a, x, block, left, right), t, "attained Schmidt amplitudes"
                )
                measured = np.vdot(x, block @ x.ravel())
                close(measured, ceiling(a, t), "attained power")
                if d == 2:
                    floor = ceiling(a, spectra[0])
                    y = (measured.real - floor) / (1 - floor)
                    z = (1 + np.sqrt(max(0, 1 - y**2))) / 2
                    close(entropy(t**2), entropy(np.array([z, 1 - z])), "binary cost")
            if d > 1:
                phased = basis @ (spectra[1] * (1j ** np.arange(d)))
                bound(np.vdot(phased, block @ phased).real, 1 - 1e-6, "phase control")
            if d == 8:
                # A swap spoils the pairing of complementary subsets.
                swapped = basis[:, [1, 0, 2, 3, 4, 5, 6, 7]] @ spectra[2]
                bound(
                    np.vdot(swapped, block @ swapped).real,
                    ceiling(a, spectra[2]) - 1e-6,
                    "complement ordering control",
                )
    x = random_matrix(n)
    coherent(a, w, sectors, x)
    coherent(a, w, sectors, np.outer(x[0], x[1]))


if __name__ == "__main__":
    rng = np.random.default_rng(119306)
    trial(np.array([2, 1]), rng)
    for m in range(2, 9):
        trial(np.ones(m), rng)
        if 3 <= m <= 6:
            trial(np.arange(m, 0, -1), rng)
            trial(np.array([9, 9, 5, 2, 2, 1][:m]), rng)
            for _ in range(3):
                trial(np.sort(rng.exponential(size=m))[::-1], rng)
    for tail in ([1], [1, 1], [3, 1], [5, 1], [4, 2], [5, 2]):
        trial(np.array([5] * 6 + tail), rng)
    print(
        "Passed Schmidt bounds and attainment for weighted m=2–6 and six leading weights equal at m=7,8."
    )
