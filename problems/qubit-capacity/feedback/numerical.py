"""Independent finite matrix checks for the feedback and projector paper.

Requires NumPy. The seed fixes the samples. No data files are read or written.
"""

from fractions import Fraction as F
from functools import reduce
from itertools import combinations, permutations, product
from math import comb, factorial, log2, pi, prod, sqrt

import numpy as np

RNG = np.random.default_rng(3748383)
Q = F(4873, 20000)
LAW = (1 - Q,) + (Q / 3,) * 3
I = np.eye(2)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])
PAULIS = (I, X, Y, Z)


def adjoint(a):
    return a.conj().swapaxes(-1, -2)


def trace(a):
    return float(a.trace().real)


def tensor(mats):
    return reduce(np.kron, mats)


def random_matrix(rows, cols):
    return RNG.normal(size=(rows, cols)) + 1j * RNG.normal(size=(rows, cols))


def density(dim):
    a = random_matrix(dim, dim)
    return a @ adjoint(a) / trace(a @ adjoint(a))


def herm(a):
    return (a + adjoint(a)) / 2


def power(a, s):
    d, u = np.linalg.eigh(herm(a))
    assert d.min() > 0
    return (u * (d**s)) @ adjoint(u)


def entropy(a):
    d = np.linalg.eigvalsh(a)
    assert min(d) > -1e-11
    return sum(-x * log2(x) for x in d if x > 1e-13)


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-10, atol=1e-11)


def positive(a):
    assert np.linalg.eigvalsh(herm(a))[0] >= -1e-10


def bell(d):
    v = np.eye(d).reshape(-1) / sqrt(d)
    return np.outer(v, v)


def dilation(n):
    """Kraus-column dilation of independent physical depolarizing channels."""
    b, e = 2**n, 4**n
    single = [sqrt(float(p)) * m for p, m in zip(LAW, PAULIS)]
    kraus = [tensor(word) for word in product(single, repeat=n)]
    v = np.stack(kraus, axis=1).reshape(b * e, b)
    close(adjoint(v) @ v, np.eye(b))
    return v


def prepared(v, dim, reference):
    raw = random_matrix(reference, dim)
    raw /= np.linalg.norm(raw)
    joint = (raw @ v.T).reshape(reference, dim, -1)
    mat = joint.reshape(reference * dim, -1)
    omega = mat @ adjoint(mat)
    nx = joint.transpose(1, 0, 2).reshape(dim, -1)
    nu = nx @ adjoint(nx)
    return raw, omega, nu, nx


def posterior(n):
    """Recover a target Schmidt-space state using a noncommuting complex filter."""
    bdim, edim = 2**n, 4**n
    ref = bdim + 1
    v = dilation(n)
    raw, omega, nu, nx = prepared(v, bdim, ref)
    rho = raw.T @ raw.conj()
    be = v @ rho @ adjoint(v)
    for b in (0.01, 0.315, 0.6, 1.5):
        s = b / (1 + b)
        inv = np.kron(np.eye(ref), power(nu, -s / 2))
        left = inv @ omega @ inv
        evals = np.linalg.eigvalsh(left)
        trace_power = sum(max(t, 0) ** (1 + b) for t in evals)
        e = (np.kron(power(nu, -s), np.eye(edim)) @ be).reshape(
            bdim, edim, bdim, edim).trace(axis1=0, axis2=2)
        z, u = np.linalg.eigh(herm(e))
        opt_eigs = np.maximum(z, 0) ** (1 + b) / trace_power
        close(sum(opt_eigs), 1)
        opt_power = (u * (opt_eigs**s)) @ adjoint(u)
        dual = trace(be @ np.kron(power(nu, -s), opt_power))
        close(trace_power ** (1 / (1 + b)), dual)
    w, a, u_trans = np.linalg.svd(nx, full_matrices=False)
    u = u_trans.T
    tau = density(bdim)
    rel = np.diag(1 / a) @ tau @ np.diag(1 / a)
    p = 1 / np.linalg.eigvalsh(rel)[-1]
    g = herm(p * w @ rel.T @ adjoint(w))
    assert np.max(np.abs(g @ nu - nu @ g)) > 1e-5
    positive(np.eye(bdim) - g)
    filt = power(g, 0.5) @ nx
    close(trace(filt @ adjoint(filt)), p)
    re = filt.T @ filt.conj() / p
    close(re, u @ tau @ adjoint(u))
    close(entropy(filt @ adjoint(filt) / p), entropy(tau))
    cost = -entropy(tau) - np.sum(np.diag(tau).real * np.log2(a * a))
    assert cost <= -log2(p) + 1e-10
    # Omitting the Schmidt transpose must change the reduced state.
    wrong = power(herm(p * w @ rel @ adjoint(w)), 0.5) @ nx
    assert np.linalg.norm(wrong.T @ wrong.conj() / p - re) > 1e-5


def instrument(n, out, count):
    q, _ = np.linalg.qr(random_matrix(count * out, n))
    mats = q.reshape(count, out, n)
    close(sum(adjoint(a) @ a for a in mats), np.eye(n))
    return mats


def transcript():
    """Compare a coherent, adaptive three-message tree with its reordered paths."""
    v = dilation(2)
    vec = (np.eye(4) @ v.T / 2).reshape(16, 16)
    state = vec @ adjoint(vec)
    probs, alice, joint_scores, costs = [], [], [], []
    paths = []
    for bob1, word in zip(instrument(4, 4, 3), ("0", "10", "11")):
        first = np.kron(np.eye(4), bob1)
        post1 = first @ state @ adjoint(first)
        for ax, a1 in enumerate(instrument(4, 2, 2)):
            second = np.kron(a1, np.eye(4))
            post2 = second @ post1 @ adjoint(second)
            replies = ("0", "1") if ax == 0 else ("00", "01", "1")
            for bob2, word2 in zip(instrument(4, 2, len(replies)), replies):
                a2 = instrument(2, 2, 1)[0]
                last = np.kron(a2, bob2)
                final = last @ post2 @ adjoint(last)
                alice_op, bob_op = a2 @ a1, bob2 @ bob1
                mass = trace(alice_op @ adjoint(alice_op)) / 4
                raw = alice_op / (2 * sqrt(mass))
                prepared_branch = (raw @ v.T).reshape(2, 4, 16)
                out = np.einsum("ij,ajk->aik", bob_op, prepared_branch).reshape(4, 16)
                joint = out @ adjoint(out)
                close(mass * joint, final)
                p = trace(joint)
                h = trace(joint @ bell(2))
                assert 0 <= h <= p <= 1
                probs.append(p)
                alice.append(mass)
                paths.append((prepared_branch, bob_op))
                joint_scores.append(mass * h)
                costs.append(len(word + word2))
    pi_actual = np.multiply(probs, alice)
    close(sum(pi_actual), 1)
    close(sum(a * 2.0 ** (-c) for a, c in zip(alice, costs)), 1)
    assert np.dot(pi_actual, costs + np.log2(probs)) >= -1e-11
    assert 0 < sum(joint_scores) < 1
    # Replacing each reply code by a free length choice violates the prefix accounting.
    assert sum(a * 0.25 for a in alice) > 1

    # Compress this tree into one test by sending the path label with repetition.
    # Discarding the duplicate orthogonal label leaves a mixture with weights a_i/A.
    A = sum(alice)
    width = (len(paths) - 1).bit_length()
    count = 2 ** max(costs)
    assert 1 <= A <= count and len(paths) == 15
    possible = np.zeros((len(paths), len(paths), 2))
    for i, (branch, _) in enumerate(paths):
        for j, (_, op) in enumerate(paths):
            out = np.einsum("ij,ajk->aik", op, branch).reshape(4, 16)
            state = out @ adjoint(out)
            possible[i, j] = trace(state), trace(state @ bell(2))
    for reps in (1, 101):
        flip = 2 * Q / 3
        err = float(sum(comb(reps, j) * flip**j * (1 - flip)**(reps - j)
                        for j in range(reps // 2 + 1, reps + 1)))
        totals = np.zeros(2)
        for i, mass in enumerate(alice):
            for j in range(2**width):
                k = (i ^ j).bit_count()
                prob = err**k * (1 - err)**(width - k)
                # The unused label goes to the first decoding branch.
                totals += (mass / A) * prob * possible[i, j % len(paths)]
        p, h = totals
        bound = min(h / p, count * h)
        if reps == 1:
            assert abs(bound - sum(joint_scores)) > 1e-5
        else:
            close(p, 1 / A)
            close(h, sum(joint_scores) / A)
            close(bound, sum(joint_scores))


def clipping():
    """Use all 4^4 phase strings in the weighted compression proof."""
    k, d, bdim, aux = 2, 2, 4, 2
    v = dilation(2)
    raw, omega, nu, _ = prepared(v, bdim, d)
    basis = instrument(bdim, bdim, 1)[0][:, :aux]
    projection = basis @ adjoint(basis)
    eig = 0.45
    xi = [sqrt(eig / d) * basis @ instrument(aux, aux, 1)[0] for _ in range(d)]
    stack = np.vstack(xi)
    effect = stack @ adjoint(stack)
    close(sum(c @ adjoint(c) for c in xi), eig * projection)
    positive(np.eye(d * bdim) - effect)
    family = np.array([np.kron(np.eye(k)[j:j+1], x) for j in range(k) for x in xi])
    positive(np.eye(k * aux) - sum(adjoint(x) @ x for x in family))
    positive(np.eye(bdim) - sum(x @ adjoint(x) for x in family))
    phases = np.array(list(product((1, -1, 1j, -1j), repeat=k*d)))
    count = len(phases)
    linear = np.einsum("ni,ijk->njk", phases, family)
    moment = sum(t @ t for t in adjoint(linear) @ linear) / count
    lhs = sum(adjoint(x) @ x for x in family)
    rhs = sum(x @ adjoint(x) for x in family)
    close(moment, lhs @ lhs + sum(adjoint(x) @ rhs @ x for x in family)
          - sum((adjoint(x) @ x) @ (adjoint(x) @ x) for x in family))
    partial = np.zeros_like(linear)
    for iteration in range(45):
        u, sigma, vh = np.linalg.svd(linear)
        clipped = (u * np.minimum(sigma[:, None, :], 1 / sqrt(2))) @ vh
        partial += clipped * 2.0 ** (-iteration)
        rest = np.einsum("ni,njk->ijk", phases.conj(), linear - clipped) / count
        linear = 2 * np.einsum("ni,ijk->njk", phases, rest)
    z = projection @ partial / sqrt(2)
    close(np.einsum("ni,njk->ijk", phases.conj(), z) / count, family / sqrt(2))
    assert np.linalg.svd(z, compute_uv=False).max() <= 1 + 1e-11
    enc = phases.reshape(count, k, d) @ raw / sqrt(k)
    close(np.mean(adjoint(enc) @ enc, axis=0), adjoint(raw) @ raw)
    waves = (enc @ v.T).reshape(count, k, bdim, -1)
    decoded = np.einsum("nbja,nibe->nijae", z.conj().reshape(count, bdim, k, aux), waves)
    amps = np.einsum("niiae->nae", decoded) / sqrt(k)
    p = np.vdot(decoded, decoded).real / count
    h = np.vdot(amps, amps).real / count
    mean_amp = amps.mean(axis=0)
    score = trace(omega @ effect)
    close(np.vdot(mean_amp, mean_amp).real, score / 2)
    assert h >= score / 2 - 1e-11
    weight = trace(nu @ projection)
    assert p <= weight + 1e-11 and weight < 1 - 1e-3
    # Completing the branch to a channel would make the mean probability one.
    assert 1 > weight


def spin_projection(n, twice_z):
    # Each total spin component is half the sum of one-site Pauli matrices.
    h = np.zeros((2**n, 2**n), dtype=complex)
    for pauli in (X, Y, Z):
        comp = sum(tensor([I] * j + [pauli] + [I] * (n - j - 1)) for j in range(n))
        h += comp @ comp
    dim = 2**n
    projector = np.eye(dim)
    for z in range(n % 2, n + 1, 2):
        if z != twice_z:
            projector = projector @ (h - z * (z + 2) * np.eye(dim)) / (
                twice_z * (twice_z + 2) - z * (z + 2))
    return projector.real


def spin_B(n, z):
    return F(comb(n, (n - z) // 2), (n + z) // 2 + 1)


def orbit(k, t):
    """Euler-coordinate quadrature for an SU(2) twirl on k pairs.

    A unit quaternion has complex coordinates with squared moduli x, 1-x
    and independent uniform phases. Phase averaging kills all nonconstant
    harmonics through 2k. Surviving polynomials in uniform x have degree <= k.
    Output order is (all of Alice, all of Bob).
    """
    nodes, weights = np.polynomial.legendre.leggauss((k + 2) // 2)
    phases = np.exp(2j * pi * np.arange(2 * k + 1) / (2 * k + 1))
    density_out = np.zeros((4**k, 4**k), complex)
    for point, w in zip(nodes, weights):
        x = (point + 1) / 2
        for r, s in product(phases, repeat=2):
            a, b = r * sqrt(x), s * sqrt(1 - x)
            rotation = np.array([[a, b], [-b.conjugate(), a.conjugate()]])
            e = rotation.T.reshape(-1) / sqrt(2)
            rho = t * np.outer(e, e.conj()) + (1 - t) * np.eye(4) / 4
            density_out += w * tensor([rho] * k) / (2 * len(phases)**2)
    return pair_to_ab(density_out, k)


def pair_to_ab(matrix, k):
    order = list(range(0, 2 * k, 2)) + list(range(1, 2 * k, 2))
    return matrix.reshape([2] * (4 * k)).transpose(
        order + [i + 2 * k for i in order]).reshape(4**k, 4**k)


def free_sites(m, ell):
    d, rest = 2**ell, 2**(m - ell)
    x = spin_projection(m, 0)
    close(x.trace(), float(spin_B(m, 0)))
    a = x.reshape(d, rest, d, rest).transpose(0, 2, 1, 3).reshape(d*d, rest*rest)
    state = (a @ adjoint(a)) / float(spin_B(m, 0))
    twirl = orbit(ell, 1)
    rhs = np.zeros_like(twirl)
    ratios = []
    for z in range(ell % 2, ell + 1, 2):
        ratio = 2**ell * spin_B(m - ell, z) / spin_B(m, 0)
        rhs += float(ratio) * np.kron(spin_projection(ell, z), np.eye(d)) @ twirl
        ratios.append(ratio)
    close(state, rhs)
    positive(state - float(min(ratios)) * twirl)
    positive(float(max(ratios)) * twirl - state)
    if ell > 1:
        assert np.linalg.norm(state - twirl) > 1e-4
    return state


def alternating():
    """The unit alternating four-pair column in Alice/Bob ordering."""
    e = [m.T.reshape(-1) / sqrt(2) for m in (I, 1j * X, 1j * Y, 1j * Z)]
    vec = np.zeros(4**4, complex)
    for order in permutations(range(4)):
        sign = (-1) ** sum(a > b for a, b in combinations(order, 2))
        vec += sign * tensor([e[j] for j in order]) / sqrt(24)
    a = vec.reshape(4, -1)
    close(a @ adjoint(a), np.eye(4) / 4)
    a2 = vec.reshape(16, -1)
    assert np.linalg.norm(a2 @ adjoint(a2) - np.eye(16) / 16) > 0.1
    return vec.reshape([2] * 8).transpose(0, 2, 4, 6, 1, 3, 5, 7).reshape(16, 16)


def projector_check():
    """Build the actual n=6, r=1 grouping state and compare two channel compressions."""
    n, m = 6, 2
    full = np.kron(alternating(), spin_projection(m, 0))
    p = spin_projection(n, 0)
    dim = round(trace(p))
    assert dim == 5
    basis = np.linalg.eigh(p)[1][:, -dim:]
    columns = []
    for group in combinations(range(n), 4):
        slots = list(group) + [i for i in range(n) if i not in group]
        ids = list(np.argsort(slots))
        grouped = full.reshape([2] * (2 * n)).transpose(
            ids + [i + n for i in ids]).reshape(2**n, 2**n)
        small = basis.T @ grouped @ basis
        close(np.linalg.norm(small), 1)
        columns.append(small.reshape(-1))
    cols = np.array(columns).T
    rho = cols @ adjoint(cols) / len(columns)
    lam = (3, 1, 1, 1)
    f = F(factorial(n) * prod(lam[i] - lam[j] + j - i for i, j in combinations(range(4), 2)),
          prod(factorial(lam[i] + 3 - i) for i in range(4)))
    assert f == 10
    close(rho @ rho * float(f), rho)
    close(rho.reshape(dim, dim, dim, dim).trace(axis1=1, axis2=3), np.eye(dim) / dim)
    change = np.kron(basis, basis)
    for q in (float(Q), 0.5):
        # The first q tests a non-nearest shell. The second has exactly n*q/3=1.
        t = 1 - 4 * q / 3
        single = t * bell(2) + (1 - t) * np.eye(4) / 4
        evolve = change.reshape([2] * (2 * n) + [dim**2])
        for j in range(n):
            moved = np.moveaxis(evolve, [j, n+j], [0, 1])
            applied = (single @ moved.reshape(4, -1)).reshape(moved.shape)
            evolve = np.moveaxis(applied, [0, 1], [j, n+j])
        compressed = (change.T @ evolve.reshape(4**n, -1)) * (2**n / dim)
        c = 2**n / dim * 0.25 * float(f) * (1-q)**3 * (q / 3)**3
        positive(compressed - c * rho)
        # The unprojected column norm would incorrectly multiply c by four.
        assert np.linalg.eigvalsh(compressed - 4 * c * rho).min() < -1e-7


def two_pairs(n, r):
    """Keep both single-hit and repeated-hit terms, with positive-order comparisons."""
    m = n - 4*r
    t = m / n
    mu = orbit(2, t)
    single = t * bell(2) + (1 - t) * np.eye(4) / 4
    positive(mu - pair_to_ab(np.kron(single, single), 2) / comb(5, 3))
    # At k=2 a single free site contributes I/4. Both free sites carry a spin correction.
    pure_twirl = orbit(2, 1)
    ff = np.zeros_like(mu)
    for z in (0, 2):
        ratio = F(4 * (m // 2) * ((m // 2 + 1) if z == 0 else (m // 2 - 1)), m * (m - 1))
        ff += float(ratio) * np.kron(spin_projection(2, z), np.eye(4)) @ pure_twirl
    if m == 8:
        close(ff, free_sites(8, 2))
    alt = alternating().reshape([2] * 8).transpose(0, 1, 4, 5, 2, 3, 6, 7).reshape(16, 16)
    repeated = alt @ adjoint(alt)
    hits = F(12*r, n*(n-1))
    free = F(m*(m-1), n*(n-1))
    other = 1 - hits - free
    eta = float(free)*ff + float(hits)*repeated + float(other)*np.eye(16)/16
    close(trace(eta), 1)
    lower = min((float(free)/t**2) * (m-2)/(m-1), float(other)/(1-t**2))
    upper = max((float(free)/t**2) * (m+2)/(m-1),
                float(other + 16*hits)/(1-t**2))
    positive(eta - lower * mu)
    positive(upper * mu - eta)
    assert np.linalg.norm(eta - mu) > 1e-8
    # Check the two-pair eigenvalues against the directly constructed matrices.
    sector = [spin_projection(2, z) for z in (0, 2)]
    sectors = [np.kron(sector[0], sector[0]),
               np.kron(sector[0], sector[1]) + np.kron(sector[1], sector[0]),
               np.kron(sector[1], sector[1])]
    for idx, weight in enumerate(((1 + 3*t*t)/16, (1 - t*t)/16, (3 + t*t)/48)):
        close(mu @ sectors[idx], weight * sectors[idx])
    residual = float(other) / 16
    weights = (float(free)*(m+2)/(m-1)/4 + residual, float(hits)/6 + residual,
               float(free)*(m-2)/(m-1)/12 + residual)
    close(eta, sum(w * sector for w, sector in zip(weights, sectors)))
    close(repeated, sectors[1] / 6)


def calibration():
    """The Z-axis alone misses a phase rotation that the X-axis detects."""
    t = 1 - 4 * float(Q) / 3
    top = (1 + t) / 2
    probes = (np.array([1, 0]), np.array([1, 1])/sqrt(2))
    for op in (I, -I, 1j*Z, 1j*X, 1j*Y):
        assert abs(np.linalg.det(op) - 1) < 1e-12
        scores = []
        for w in probes:
            pure = np.outer(w, w)
            rotated = op @ (t*pure + (1-t)*I/2) @ adjoint(op)
            p = trace(pure @ rotated)
            close(p, t * abs(w @ op @ w)**2 + (1-t)/2)
            scores.append(p)
        if np.allclose(op, I) or np.allclose(op, -I):
            close(scores, [top, top])
        else:
            assert min(scores) < top - 0.5
        if np.allclose(op, 1j*Z):
            close(scores[0], top)
            assert scores[1] < top - 0.5


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for n in (1, 2):
        for _ in range(3):
            posterior(n)
    print("24 weighted entropy dualities and 6 noncommuting Schmidt filters passed.")
    transcript()
    clipping()
    print("Adaptive prefix tree and all 256 phase choices in the compression passed.")
    for m in (4, 6, 8):
        for ell in range(1, min(m//2, 3)+1):
            free_sites(m, ell)
    projector_check()
    two_pairs(24, 4)
    two_pairs(60000, 4873)
    calibration()
    print("Spin reductions, six-site projector and two-pair target marginal passed.")
    print("All finite numerical checks and negative controls passed.")
