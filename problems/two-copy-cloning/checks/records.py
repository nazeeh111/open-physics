#!/usr/bin/env python3
"""Regression tests for records.tex. Run python3 -IB checks/records.py
with NumPy installed. Floating point tests check identities in examples.
The rational flag bound is checked separately using fractions.
"""
from fractions import Fraction as Q
from itertools import product
from math import floor
import sys

import numpy as np

rng = np.random.default_rng(726451)
digits = (0, 1)


def norm(a):
    return float(np.linalg.norm(a))


def close(a, b, tol=2.e-11):
    error = norm(np.asarray(a) - np.asarray(b))
    assert error <= tol, error


def nontrivial(a, b, tol=0.001):
    error = norm(np.asarray(a) - np.asarray(b))
    assert error > tol, error


def unitary(n):
    z = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
    return np.linalg.qr(z)[0]


def real(a):
    return np.block([[a.real, -a.imag], [a.imag, a.real]])


def site_swap(a):
    # Each column lands in two physical bits followed by one private space.
    return a.reshape(2, 2, -1, a.shape[-1]).swapaxes(0, 1).reshape(a.shape)


def complex_transfer():
    """Compute the transfer twice, before and after the four-label lift."""
    n = 4
    u, c, b, d = (unitary(2*n).reshape(2*n, 2, n).transpose(1, 0, 2)
                  for _ in range(4))
    e, f, g, h = (unitary(n) for _ in range(4))
    lam = np.array([.8, .1, .23, 0.])
    mu = np.array([.44, .61, 0., .11])
    xp = (e*lam) @ f.T
    xq = (g*mu) @ h.T
    # Each slot has its own real/imaginary bit. Put it last in
    # residual and physical indices when applying the permutation.
    def ri(m, q):
        return real(m).reshape(2, q, -1, 2*n).transpose(1, 0, 2, 3).reshape(
            4*n, 2*n)

    aa = np.zeros((2, 4, 4*n, 4, 2*n))
    x = np.zeros((4, 2*n, 4, 2*n))
    for p, block in enumerate([real(xp), real(xq).T, real(xq), real(xp).T]):
        x[p, :, p ^ 3, :] = block
        for i in digits:
            gate = [u[i], d[i].conj(), site_swap(c[i]), site_swap(b[i].conj())][p]
            aa[i, p, :, p, :] = ri(gate, 4)
    nontrivial(real(xq).T, real(xq.T))
    x = x.reshape(8*n, 8*n)
    assert np.array_equal(x, x.T)
    a = aa.reshape(2, 16*n, 8*n)
    # The leftmost dimension of G is the first tested input bit.
    gate = np.column_stack(a)
    close(gate.T @ gate, np.eye(16*n))
    st = gate.reshape(4, 2, 2, n, 16*n)[[2, 3, 0, 1]].swapaxes(1, 2)
    w = gate.T @ st.reshape(gate.shape)
    close(w, w.T)
    t = (w @ np.kron(np.eye(2), x)).reshape(2, 8*n, 2, 8*n)
    trans = (t-t.transpose(0, 3, 2, 1)).reshape(2, 4, 2*n, 2, 4, 2*n)
    weights = np.zeros((n, n))
    for i, j in product(digits, repeat=2):
        r = u[i].conj().T @ c[j]
        s = d[i].conj().T @ b[j]
        y = r @ xq - xp @ s.T
        z = r.conj().T @ xp - xq @ s.conj()
        close(trans[i, 0, :, j, 1, :], real(y))
        close(trans[j, 2, :, i, 3, :], real(z))
        nontrivial(trans[i, 0, :, j, 1, :], real(r @ xq-xp @ s.conj().T))
        ca = e.conj().T @ r @ g
        cb = (h.conj().T @ s @ f).T
        close(e.conj().T @ y @ h.conj(), ca*mu-lam[:, None]*cb)
        close((g.conj().T @ z @ f.conj()).conj().T, lam[:, None]*ca-cb*mu)
        weights += abs(ca)**2
    close(weights.sum(axis=0), 2)
    close(weights.sum(axis=1), 2)


def flatten(x, first):
    # Always put Alice's private space on the left.
    return x.transpose((1, 2, 0, 3) if first else (0, 2, 1, 3)).reshape(
        2*x.shape[2], 2*x.shape[3])


def schmidt(x, first):
    u, s, r = np.linalg.svd(flatten(x, first), full_matrices=False)
    active = s > 1.e-13
    return u[:, active], s[active], r[active, :].T


def op(f, h):
    e, w = np.linalg.eigh(h)
    return (w*f(e)) @ w.conj().T


def tensors(x):
    u, lam, r = schmidt(x, True)
    v, mu, s = schmidt(x, False)
    na, nb = x.shape[2:]
    u = u.reshape(2, na, -1)
    v = v.reshape(2, na, -1)
    r = r.reshape(2, nb, -1)
    s = s.reshape(2, nb, -1)
    a = np.einsum('tai,laj->ijlt', u.conj(), v)
    b = np.einsum('tbj,lbi->ijlt', s.conj(), r)
    for l, t in product(digits, repeat=2):
        left = np.einsum('ai,tbj,tab->ij', u[t].conj(), s.conj(), x[l])
        right = np.einsum('tai,bj,tab->ij', u.conj(), s[t].conj(), x[l])
        close(left, mu*a[:, :, l, t])
        close(right, lam[:, None]*b[:, :, l, t])
    close(np.einsum('ijlt,ijlt,j->i', a.conj(), b, mu), lam)
    return u, lam, r, v, mu, s, a, b


def theta(t):
    return (np.pi/2)*np.clip(np.minimum(t, 3-t), 0, 1)


def filters(x, check_record=False):
    u, lam, r, v, mu, s, a, b = tensors(x)
    na, nb = x.shape[2:]
    lx, ly = np.log2(lam), np.log2(mu)
    live = list(range(1, floor(min(lx.min(), ly.min()))-5, -1))
    cont = np.eye(na, dtype=complex)
    stop = []
    bands = []
    ideal = []
    prod = np.ones_like(ly)
    for k in live:
        d = np.einsum('tai,i,tbi->ab', u, theta(lx-k), u.conj())
        close(d, d.conj().T)
        close(np.einsum('laj,ab,lbj->j', v.conj(), d, v),
              np.einsum('i,ijlt->j', theta(lx-k), abs(a)**2))
        # Contraction of the two projected arrays gives D_k x and X[theta_k]
        # in the same basis on Bob. This uses the completely different X split.
        xx = np.einsum('tai,lbi,i->ltab', u, r, lam*theta(lx-k))
        rhs = np.einsum('ab,ltbc->ltac', d, x)-xx
        coeff = np.einsum('ltab,tbj->laj', rhs, s.conj())
        transfer = a*mu[None, :, None, None]-b*lam[:, None, None, None]
        close(coeff, np.einsum('tai,i,ijlt->laj', u, theta(lx-k), transfer))
        if check_record:
            close(coeff, 0)
        g = op(lambda t: np.clip(t, 0, np.pi/2), d)
        c = op(np.cos, g)
        a1 = op(np.sin, g)
        stop.append(a1 @ cont)
        cont = c @ cont
        bands.append((d, c))
        ideal.append(np.sin(theta(ly-k))*prod)
        prod *= np.cos(theta(ly-k))
    close(prod, 0)
    close(sum(z.conj().T @ z for z in stop+[cont]), np.eye(na))
    close(np.linalg.norm(ideal, axis=0), 1)
    for j, tj in enumerate(ly):
        h = v[:, :, j].T
        step = np.eye(na)
        cost = 0
        for k, (d, c) in zip(live, bands, strict=True):
            if k <= tj+1:
                break
            step = c @ step
            cost += np.vdot(h, d @ h).real
        assert 2*(1-np.vdot(h, step @ h).real) <= 4*cost+1.e-12
        if check_record:
            close(cont @ h, 0)
            for z, p in zip(stop, ideal, strict=True):
                close(z @ h, p[j]*h)
    return max(norm(d @ e - e @ d) for d, _ in bands for e, _ in bands)


def samples():
    n, m = 5, 6
    z = rng.normal(size=(2, 2, n, m)) + 1j*rng.normal(size=(2, 2, n, m))
    z[:, :, :, 1] *= 0.04
    z[:, :, -1, :] *= .008
    assert filters(z/norm(z)) > .01
    x = 0
    e, f = unitary(n), unitary(m)
    for i, amp in enumerate([1, .7, .04, .017, .00051]):
        # Product lines with orthogonal private labels. The lines need not
        # be orthogonal or real, and the two private sizes differ.
        x += amp*np.einsum('i,j,a,b->ijab', unitary(2)[0], unitary(2)[1],
                          e[i], f[i])
    close(filters(x/norm(x), True), 0)


def flag_tests():
    # For integer m, r=(m+1/2)^(-1/2), t=(m+3/2)^(-1/2) give
    # p(log2 r), p(log2 t) = +1,-1 for p(x)=sin(pi*4^(-x)) and m even.
    # The squared lower bound is rational, including the floor for n.
    prev = Q(0)
    for m in [16, 256, 4096, 65536, 1048576]:
        r2, t2 = Q(2, 2*m+1), Q(2, 2*m+3)
        n = 1 // (r2+t2)
        assert n == m//2
        squared = 4*n*r2*t2/(r2+t2)
        assert prev < squared < 1
        assert squared == Q(m, m+1)
        # b^2 = (r^2-t^2)^2 / (4(r+t)^2); t < r.
        nb2_upper = n*(r2-t2)**2/(16*t2)
        assert 0 < nb2_upper < Q(1, m*m)
        prev = squared
    assert prev > Q(999999, 1000000)

    # An unrestricted private matrix acts with the same scalar on
    # both entries in each desired row. Solve the full least-squares
    # problem, including the unused output coordinates.
    for r, t, p, q in [(0.69, 0.64, 1., -1.), (0.38, 0.35, -.4, .6)]:
        a, b = (r+t)/2, (r-t)/2
        d, o = (r*p+t*q)/2, (r*p-t*q)/2
        def state(v, w):
            z = np.zeros((2, 2, 2, 2))
            for i, j in product(digits, repeat=2):
                z[j, i, i, j] = v if i == j else w
            return z
        x = state(a, b)
        z = state(d, o)
        matrices = np.eye(4).reshape(4, 2, 2)
        coords = np.einsum('rab,ijbk->rijak', matrices, x).reshape(4, -1).T
        # Include all real and imaginary matrix entries.
        design = np.block([[coords, 0*coords], [0*coords, coords]])
        target = np.r_[z.ravel(), np.zeros(z.size)]
        solution = np.linalg.lstsq(design, target, rcond=None)[0]
        close(norm(design @ solution-target)**2, 2*(a*o-b*d)**2/(a*a+b*b))
        close(a*o-b*d, r*t*(p-q)/2)


def pauli_and_slots():
    x = np.array([[0, 1], [1, 0]])
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    pauli = [x, y, z]
    eye = np.eye(2)
    def pieces(p):
        w = p.reshape(2, 2, 2, 2)
        t = np.trace(w, axis1=0, axis2=2)
        axes = [np.einsum('ji,iajb->ab', q, w) for q in pauli]
        h = 2*p-np.kron(eye, t)
        d = t-eye
        close(h, sum(np.kron(q, b) for q, b in zip(pauli, axes, strict=True)))
        close(sum(b @ b for b in axes), eye-d @ d)
        return axes, d, h
    for ra, rb in [(1, 3), (2, 2), (3, 1)]:
        r, s = unitary(4)[:, :ra], unitary(4)[:, :rb]
        r, s = r @ r.conj().T, s @ s.conj().T
        a, d, h = pieces(r)
        b, e, g = pieces(s)
        def left(m):
            return np.kron(m, eye)
        def right(m):
            t = left(m).reshape((2,)*6)
            return t.transpose(0, 2, 1, 3, 5, 4).reshape(8, 8)
        nontrivial(left(r) @ right(s), right(s) @ left(r))
        da, db = left(np.kron(eye, d)), right(np.kron(eye, e))
        ha, hb = left(h), right(g)
        diff = ha-hb
        def term(i):
            return np.kron(np.kron(eye, a[i]), eye)-np.kron(np.eye(4), b[i])
        close(sum(term(i) @ term(i) for i in range(3)),
              diff @ diff+da @ ha+ha @ da+db @ hb+hb @ db)
        v = unitary(8)[:, 0]
        blocks = v.reshape(2, 2, 2)
        ar, bs = r.reshape((2,)*4), s.reshape((2,)*4)
        disc = sum(norm(ar[i, :, t, :] @ blocks[j] -
                        blocks[i] @ bs[j, :, t, :].T)**2
                   for i, j, t in product(digits, repeat=3))
        close(disc, (np.vdot(v, (2*np.eye(8)+da+db) @ v)
                     - 2*np.vdot(left(r) @ v, right(s) @ v).real).real)

    # On the Bell vector, a left operator mirrors its transpose. Use
    # disjoint packets for the two eigenvalues of each Pauli operator.
    # The same slot order should fail for this noncommuting family.
    good, bad, mass = 0., 0., 0.
    for signs in product((1, -1), repeat=6):
        branches = [(eye+u*v)/2 for u, v in zip(signs, pauli*2, strict=True)]
        alice = eye
        bob = eye
        wrong = eye
        for p in branches:
            alice = p @ alice
            bob = bob @ p.T
            wrong = p.T @ wrong
        good += norm(alice-bob.T)**2/2
        bad += norm(alice-wrong.T)**2/2
        mass += norm(alice)**2/2
    close(good, 0)
    close(bad, 2)
    close(mass, 1)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O so that assertions are enabled.")
    complex_transfer()
    print("Both transfer orders, conjugations and weight sums checked.")
    samples()
    print("Private filters checked with unequal dimensions and complex data.")
    flag_tests()
    print("Exact flag obstruction and unrestricted least squares checked.")
    pauli_and_slots()
    print("Pauli identities and reverse order for all 64 outcomes checked.")
