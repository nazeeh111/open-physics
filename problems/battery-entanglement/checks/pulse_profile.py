"""Sharp fixed-protocol costs and time profiles for the Pauli register.

Run with python3 -OB -Werror checks/pulse_profile.py. Uses NumPy only.
"""

from functools import reduce
from itertools import product
from math import comb, factorial, log, prod, sqrt

import numpy as np

I = np.eye
X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]], complex)
Z = np.diag([1.0, -1.0])
PAULI = (I(2), X, Y, Z)


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def zero(mat, label="matrix equality", atol=5e-11):
    x = np.max(abs(mat))
    check(x < atol, (label, x))


def kron(*mats):
    return reduce(np.kron, mats)


def adj(a):
    return a.conj().swapaxes(-2, -1)


def signcube(m):
    return 1 - 2 * ((np.arange(1 << m)[:, None] >> np.arange(m)) & 1)


def walsh(m):
    return np.array(
        [[(-1) ** ((i & j).bit_count()) for i in range(1 << m)] for j in range(1 << m)]
    )


def commutation(r):
    m = len(r)
    return np.array([[round(np.trace(a @ b @ a @ b).real / m) for a in r] for b in r])


def average_profile(v):
    catalan = [comb(2 * j, j) // (j + 1) for j in range(32)]
    f = sum(
        (-1) ** j * c * v ** (2 * j) / factorial(2 * j) for j, c in enumerate(catalan)
    )
    fp = sum(
        (-1) ** j * c * v ** (2 * j - 1) / factorial(2 * j - 1)
        for j, c in enumerate(catalan)
        if j
    )
    return f, fp


def projectors_test(r):
    """The two-qubit Pauli representation, with non-real words and extra copies."""
    m = len(r)
    bell = np.array(
        [kron(a, b).reshape(-1) / sqrt(m) for a, b in product(PAULI, repeat=2)]
    ).T
    zero(adj(bell) @ bell - I(m * m))
    li = np.array([kron(a, a.T) for a in r])
    labels = np.array([adj(bell) @ a @ bell for a in li])
    values = np.diagonal(labels, axis1=1, axis2=2).T
    signs = np.rint(values.real)
    zero(values - signs)
    zero(labels - np.array([np.diag(v) for v in signs.T]))
    check(len(np.unique(signs, axis=0)) == 2**m, "distinct labels")
    l2 = np.mean(li, axis=0)
    l2 = l2 @ l2
    zero(np.diag(adj(bell) @ l2 @ bell) - np.mean(signs, axis=1) ** 2)
    wrong = np.mean([kron(a, a) for a in r], axis=0)
    check(np.linalg.norm(wrong @ bell[:, 0]) < 0.1, "transpose fault injection")
    for w in bell.T:
        p = np.outer(w, w.conj())
        pt = p.reshape(m, m, m, m).swapaxes(1, 3).reshape(m * m, -1)
        zero(pt @ pt - I(m * m) / m**2, "partial transpose norm")
        q = kron(I(2), p)
        ptq = q.reshape(2 * m, m, 2 * m, m).swapaxes(1, 3).reshape(2 * m * m, -1)
        zero(ptq @ ptq - I(2 * m * m) / m**2, "multiplicity")
    # The isotropic upper comparison has the flat symmetric second moment.
    p = np.outer(bell[:, 0], bell[:, 0].conj())
    mix = p / m + ((1 - 1 / m) / (m * m - 1)) * (I(m * m) - p)
    flip = I(m * m).reshape(m, m, m, m).swapaxes(0, 1).reshape(m * m, m * m)
    zero(
        mix.reshape(m, m, m, m).swapaxes(1, 3).reshape(m * m, -1)
        - (I(m * m) + flip) / (m * (m + 1))
    )
    for w in np.linspace(0.0, 1.0, 33):
        psi = sqrt(w) * bell[:, 0]
        psi[1] += sqrt(1 - w)
        check(np.vdot(psi, l2 @ psi).real >= w - 1.0e-10, "squared sign objective")
        vals = np.linalg.svd(psi.reshape(m, m), compute_uv=False) ** 2
        S = -sum(p * log(p) for p in vals if p > 0)
        h = -sum(p * log(p) for p in (w, 1 - w) if p > 0)
        check(S <= h + w * log(m) + 1.0e-10, "pure entropy bound")
    return li, bell, signs


def pulse():
    # Use the active X-eigenbasis, so Z_i flips bit i.
    m = 4
    r = np.array([kron(Y, I(2)), kron(Z, I(2)), kron(I(2), X), kron(I(2), Y)])
    li, bell, signs = projectors_test(r)
    k = 1.5
    nspin = 2**m
    d = nspin * 2 * m * m
    bdag = np.array([[0.0, 0.0], [1.0, 0.0]])
    nf = bdag @ bdag.T
    g = np.zeros((d, m * m), complex)
    g[: m * m] = I(m * m) / sqrt(2)
    c = np.zeros((d, d), complex)
    coupling = np.zeros_like(c)
    n = np.zeros_like(c)
    weighted = np.zeros_like(c)
    for i in range(m):
        flip = I(nspin)[np.arange(nspin) ^ (1 << i)]
        ni = np.diag((np.arange(nspin) >> i) & 1)
        c += kron(flip, I(2 * m), r[i].T)
        n += kron(ni, I(2 * m * m))
        coupling += kron(ni @ flip, bdag, r[i], I(m))
        offset = (2 * (1 << i) + 1) * m * m
        g[offset : offset + m * m] = -kron(r[i], I(m)) / sqrt(2 * m)
        weighted += kron(ni, Y, li[i])
    h = coupling + adj(coupling) + k * (n - kron(I(nspin), nf, I(m * m)))
    power = 1j * (c @ h - h @ c) / m
    dominant = kron(I(nspin), Y, np.mean(li, axis=0))
    zero(
        power - dominant - (1j * k * (c @ n - n @ c) - 2 * weighted) / m,
        "power identity",
    )
    zero(adj(g) @ g - I(m * m))
    zero(h @ g + sqrt(m) * g, "ground")
    heig = np.linalg.eigvalsh(h)
    zero(heig[: m * m] + sqrt(m), "all lowest levels")
    check(heig[m * m] > -sqrt(m) + 0.1, "no extra logical ground state")
    vals, vecs = np.linalg.eigh(c)
    cnorm = max(abs(vals))
    check(cnorm <= k * sqrt(m), "signed bound")
    x0 = g @ bell
    x0c = adj(vecs) @ x0
    allsign = signcube(m)
    ds = np.einsum("si,ijk->sjk", allsign, r.swapaxes(1, 2)) / sqrt(m)
    de, dv = np.linalg.eigh(ds)
    peak = 0.0
    maxres = 0.0
    for u in [0.0, 0.01, 0.125, 0.5, 1.0, 1.75, 3.0]:
        theta = u * sqrt(m) / cnorm
        psi = vecs @ (np.exp(-1j * u * vals / cnorm)[:, None] * x0c)
        prob = adj(psi) @ power @ psi
        lead = adj(psi) @ dominant @ psi
        zero(prob - np.diag(np.diag(prob)), "joint sign dephasing")
        peak = max(peak, max(abs(np.diag(prob))))
        w = (dv * np.exp(-1j * theta * de)[:, None, :]) @ adj(dv)
        flag = np.zeros(m * m)
        for j, z in enumerate(signs):
            aux = np.einsum("si,ijk->sjk", allsign * z, r.swapaxes(1, 2)) / sqrt(m)
            left = np.array([kron(I(m), a) @ bell[:, j] for a in w])
            right = np.array([kron(I(m), a) @ bell[:, j] for a in w @ aux])
            flag[j] = -np.vdot(left @ np.mean(li, axis=0).T, right).imag / nspin
        residual = max(abs(flag - np.diag(lead)))
        maxres = max(maxres, residual)
        zero(flag - np.diag(lead), "two flag expression")
        check(
            max(abs(flag - np.diag(prob)))
            <= (4 * u * (1 + u) + 2 * u * k * cnorm) / m + 1.0e-10,
            "commutator correction",
        )
    print(
        f"m=4. Dimension {d}, {m * m} logical ground signs, seven times. "
        f"Peak sample={peak:.6g}. Largest flag error={maxres:.3g}."
    )


def fourier():
    m = 8
    r = np.array(
        [
            kron(Y, I(2), I(2)),
            kron(Z, I(2), I(2)),
            kron(I(2), X, I(2)),
            kron(I(2), Y, I(2)),
            kron(I(2), I(2), X),
            kron(I(2), I(2), Z),
            kron(Y, X, Z),
            kron(X, Z, Y),
        ]
    )
    mat = r.swapaxes(1, 2)
    chi = commutation(r)
    K = np.linalg.norm(chi, 2) / sqrt(m)
    cube = signcube(m)
    n = 2**m
    ds = np.einsum("si,ijk->sjk", cube, mat) / sqrt(m)
    labels = []
    matrices = []
    for j in range(n):
        pick = (j >> np.arange(m)) & 1
        labels.append(np.prod(chi[:, pick.astype(bool)], axis=1))
        matrices.append(reduce(np.matmul, mat[pick.astype(bool)], I(m)))
    lam = (cube @ np.array(labels).T) / m
    means = cube.mean(axis=1)
    for l in range(1, m + 1):
        col = np.array([j.bit_count() == l for j in range(n)])
        check(
            np.max((lam[:, col] ** 2).sum(axis=1))
            <= K * K * comb(m, l - 1) / l + 1.0e-10,
            "label mass per degree",
        )
    for p in range(1, 7):
        pw = np.linalg.matrix_power(ds, 2 * p - 1)
        # Use linearity in eta to compute all 256 weighted moments.
        val = np.einsum("si,sab,ibc->iac", cube, pw, mat) / (sqrt(m) * n)
        averaged = np.einsum("si,iab->sab", cube, val)
        mean = np.trace(averaged, axis1=1, axis2=2) / m
        zero(
            averaged - mean[:, None, None] * I(m), "weighted odd moment scalar", 1.0e-7
        )
        catalan = comb(2 * p, p) // (p + 1)
        bound = prod(range(1, 2 * p, 2)) * (K / sqrt(m) + p * (p - 1) / m)
        check(max(abs(mean - means * catalan)) <= bound + 1.0e-9, "Catalan estimate")
    de, dv = np.linalg.eigh(ds)
    maxratio = 0.0
    for theta in [0.0, 0.01, 0.1, 0.5, 1.0, 2.0]:
        w = (dv * np.exp(-1j * theta * de)[:, None, :]) @ adj(dv)
        wh = np.einsum("is,sjk->ijk", walsh(m), w) / n
        coeffs = np.einsum("ijk,ijk->i", wh, np.conj(matrices)) / m
        zero(wh - coeffs[:, None, None] * matrices, "Walsh Pauli coefficient")
        limits = (theta / sqrt(m)) ** np.array([i.bit_count() for i in range(n)])
        check(max(abs(coeffs) - limits) < 1.0e-10, "Duhamel derivative")
        fluct = (lam[:, 1:] ** 2) @ (abs(coeffs[1:]) ** 2)
        bound = K**2 * np.expm1(theta * theta) / m
        check(max(fluct) <= bound + 1.0e-12, "constant mode variance")
        if theta:
            maxratio = max(maxratio, max(fluct) / bound)
    print(
        f"m=8. All 256 signs, six moments and six times. "
        f"Largest variance/bound={maxratio:.6g}."
    )


def empirical():
    rng = np.random.default_rng(202702)
    theta = 0.8
    f, fp = average_profile(theta)
    for m in [16, 64, 128]:
        n = 48
        r = np.array(
            [
                kron(*(PAULI[i] for i in row))
                for row in rng.integers(4, size=(m, m.bit_length() - 1))
            ]
        )
        eta = np.ones(m)
        eta[: m // 4] = -1
        signs = rng.choice((-1, 1), size=(n, m))
        ds = (signs @ r.reshape(m, -1)).reshape(n, m, m) / sqrt(m)
        wt = ((signs * eta) @ r.reshape(m, -1)).reshape(n, m, m) / sqrt(m)
        de, dv = np.linalg.eigh(ds)
        w = (dv * np.exp(-1j * theta * de)[:, None, :]) @ adj(dv)
        a = np.trace(w, axis1=1, axis2=2).mean() / m
        b = np.einsum("ijk,ikj->", w, wt) / (n * m)
        print(
            f"m={m} sample means. |a−f|={abs(a - f):.4g}, "
            f"|b−iλf'|={abs(b - 1j * eta.mean() * fp):.4g}."
        )
        check(abs(a - f) < 0.1 and abs(b - 1j * eta.mean() * fp) < 0.12, "sample means")


if __name__ == "__main__":
    pulse()
    fourier()
    empirical()
