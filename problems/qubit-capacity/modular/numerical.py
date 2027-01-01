"""Direct receiver, environment and decoding tests. Python >=3.11, NumPy."""
from itertools import product

import numpy as np


P = np.array([[[1, 0], [0, 1]], [[0, 1], [1, 0]],
              [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
TARGET = 10127 / 15000


def close(a, b, tol=1e-9):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def positive(a, tol=2e-8):
    close(a, a.conj().T)
    assert np.linalg.eigvalsh(a)[0] >= -tol


def tensor(items):
    out = np.array([[1.]])
    for a in items:
        out = np.kron(out, a)
    return out


def random_complex(rng, *shape):
    return rng.normal(size=shape) + 1j*rng.normal(size=shape)


def local(t):
    p = np.array([1+3*t, 1-t, 1-t, 1-t])/4
    v = np.concatenate([np.sqrt(q)*u for q, u in zip(p, P)])
    lift = np.einsum('aij,bjk,cki->abc', P, P, P)/2*np.sqrt(p[None, :, None]/p[None, None, :])
    f = np.concatenate([np.kron(np.eye(4), u)@v for u in P], axis=1)
    g = np.concatenate([np.kron(u.conj().T, np.eye(2))@v for u in lift], axis=1)
    fm = np.linalg.inv(f)

    def pt(a):
        return a.reshape(4, 2, 4, 2).transpose(2, 1, 0, 3).reshape(8, 8)

    k = fm.conj().T@pt(g.conj().T@g)@fm
    j = fm.conj().T@pt(f.conj().T@f)@fm
    r, R = p[0]/p[1], (1+t)/(1-t)
    k2, k4 = (r*r+4*r+18-4/r-3/r**2)/16, ((r-1)**2+2+2/r)/4
    close(np.linalg.eigvalsh(k), sorted([1.]*2+[k2]*2+[k4]*4))
    close(np.linalg.eigvalsh(j), sorted([1.]*2+[R*(1-3*t)/(1+3*t)]*2+[R]*4))
    close(k@v, v)
    close(j@v, v)
    assert np.linalg.norm(g.conj().T@g-pt(g.conj().T@g)) > 0.01
    return k, j, v, p, lift, max(1, k2, k4), R


def words(n):
    wt = lambda u: sum(v != 0 for v in u)
    labels = sorted(product(range(4), repeat=n), key=wt)
    return (np.array([tensor(P[i] for i in u) for u in labels]),
            np.array([wt(u) for u in labels]), labels)


def site_apply(op, a, axis):
    return np.moveaxis(np.tensordot(op, a, axes=(1, axis)), 0, axis)


def product_form(op, a, n):
    w = a
    for i in range(n):
        w = site_apply(op, w, i)
    return np.vdot(a, w)


def channel_kraus(n, t):
    p = [(1+3*t)/4]+[(1-t)/4]*3
    return np.array([tensor(np.sqrt(p[j])*P[j] for j in u)
                     for u in product(range(4), repeat=n)])


def average(ops, a):
    return (ops@a@ops.conj().transpose(0, 2, 1)).sum(axis=0)


def receiver_gram(b, pauli):
    values, u = np.linalg.eigh(b)
    assert values[0] > 0
    weighted = np.einsum('ij,ajk,kl,l->ila', u.conj().T, pauli, u, np.sqrt(values))
    a = weighted.reshape(values.size**2, -1)
    logratio = np.log(values[None, :]/values[:, None]).ravel()
    return a, np.linalg.qr(a)[0], logratio


def test_state(rng, n, t, x, separable=False):
    d = 2**n
    k, j, v, _, lift, K, R = local(t)
    z, degree, labels = words(n)
    ops = channel_kraus(n, t)
    # x holds the amplitudes of a purification, with one column per reference label.
    x = x/np.linalg.norm(x)
    rho = x@x.conj().T
    w = np.einsum('aij,jk->iak', ops, x).reshape(d, -1)
    b = w@w.conj().T
    close(b, average(ops, rho))
    a, ort, h = receiver_gram(b, z)
    direct = np.einsum('aij,jk->ika', z, w).reshape(d*w.shape[1], -1)
    close(a.conj().T@a, direct.conj().T@direct)
    positive(np.diag(degree*np.log(2*K))-ort.conj().T@(h[:, None]*ort))

    for level in range(n+1):
        m = ort[:, degree <= level]
        pos = m.conj().T@(np.exp(h)[:, None]*m)
        rev = m.conj().T@(np.exp(-h)[:, None]*m)
        eye = np.eye(m.shape[1])
        positive((R if separable else K)**level*eye-pos)
        positive(R**level*eye-rev)
        positive(rev-R**(-level)*eye)
        # Supremum of the projection comparison by an independent SVD.
        factor = m.conj().T*np.exp(h/2)[None, :]
        close(np.linalg.svd(factor, compute_uv=False)[0]**2, np.linalg.eigvalsh(pos)[-1])

    co = random_complex(rng, d*d)
    L = sum(c*tensor(lift[i] for i in u) for c, u in zip(co, labels))
    L = np.kron(L, np.eye(x.shape[1]))
    Y = np.einsum('a,aij->ij', co, z)
    close(Y@w, w@L.T)
    # Regroup environment and receiver axes by physical site.
    def paired(y):
        a0 = (y@w).reshape((2,)*n+(4,)*n+(x.shape[1],))
        order = [idx for i in range(n) for idx in (n+i, i)] + [2*n]
        return a0.transpose(order).reshape((8,)*n+(x.shape[1],))
    vy = paired(Y)
    close(product_form(k, vy, n), np.linalg.norm(w@L.conj())**2)
    close(product_form(j, vy, n), np.linalg.norm(Y.conj().T@w)**2)
    # The log and the usual Pauli commutators are evaluated separately.
    for test in [Y, Y+Y.conj().T]:
        vt = paired(test)
        coord = a@(np.einsum('aij,ij->a', z.conj(), test)/d)
        mass = abs(coord)**2
        skew = h@mass
        curv = np.expm1(h)@mass
        energy, layer = 0., 0.
        q = np.eye(8)-v@v.conj().T
        for i in range(n):
            layer += np.linalg.norm(site_apply(q, vt, i))**2
            for u in P:
                ui = tensor(u if s == i else P[0] for s in range(n))
                energy += np.linalg.norm((test-ui@test@ui)@w)**2/4
        kt = (1-t)*(1+3*t)/(2*(1+t))
        assert (1-t)/(2-t)*energy <= layer+1e-8 <= kt*energy+2e-8
        assert skew <= curv+1e-8 <= (K**n-1)/n*layer+2e-8
        if separable:
            assert skew <= (1+t)/(2+t)*np.log(R)*energy+1e-8
        if test is not Y:
            D = -np.expm1(-h/2)@mass
            assert 4*D <= skew+1e-8
            if D > 1e-12:
                assert skew <= D*(4+np.log(curv/D))+1e-8
    for level in range(1, n+1):
        coeff = co*(degree <= level)
        P0 = np.linalg.norm(a@coeff)**2
        W = np.linalg.norm(np.exp(-h/2)*(a@coeff))**2
        pullback = np.einsum('a,aij->ij', coeff*t**degree, z)
        G = np.linalg.norm(pullback@x)**2
        A = 1+(3*t-1)/(3*t+1)*R**level
        assert P0-W <= A*(P0-G)+1e-8
        s = (-np.log(1-(1-R**-level)/A)/(level*np.log(R))
             if level > 1 else np.log((1+t)/(2*t**2))/np.log(R))
        assert G <= P0**(1-s)*W**s+1e-8
    return a, ort, h


def qr(rng, h, w):
    return np.linalg.qr(random_complex(rng, h, w))[0]


def code(rng, n, m, t, simple=False):
    d = 2**n
    if simple:
        # Use the first log2(m) wires and trace out the rest.
        enc = np.kron(np.eye(m), np.eye(d//m)[:, :1])[None, :, :]
        dec = np.stack([np.kron(np.eye(m), e[None, :]) for e in np.eye(d//m)])
    else:
        enc = qr(rng, 2*d, m).reshape(2, d, m)
        dec = qr(rng, d*m, d).reshape(d, m, d)
    noise = channel_kraus(n, t)
    dec_adj = dec.conj().transpose(0, 2, 1)
    whole = (dec[:, None, None]@noise[None, :, None]@enc[None, None]).reshape(-1, m, m)
    F = (abs(np.trace(whole, axis1=1, axis2=2))**2).sum()/m**2
    eps = 1-F
    b = average(noise, average(enc, np.eye(m)/m))
    if simple:
        close(F, ((1+3*t)/4)**int(np.log2(m)))
    # A cyclic shift in an arbitrary basis, giving an exactly traceless unitary.
    basis = qr(rng, m, m)
    U = basis@np.roll(np.eye(m), 1, axis=0)@basis.conj().T
    X = average(dec_adj, U)
    err = []
    for i in range(m):
        ket = basis[:, i]
        bi = average(noise, average(enc, np.outer(ket, ket.conj())))
        err.append(1-np.vdot(ket, average(dec, bi)@ket).real)
    delta = np.mean(err)
    assert delta <= eps+1e-9
    _, _, _, _, _, K, _ = local(t)
    z, deg, _ = words(n)
    a, ort, _ = receiver_gram(b, z)
    coord = a@(np.einsum('aij,ij->a', z.conj(), X)/d)
    assert np.linalg.norm(coord) >= 1-2*eps-1e-9
    for j in range(n+1):
        value = np.linalg.norm(ort[:, deg <= j].conj().T@coord)
        assert value <= (1+K**(j/2))*np.sqrt(delta)+1e-9
    # Compute the adjoint Choi matrix and its partial transpose independently.
    blocks = np.array([[average(dec_adj, np.outer(a0, b0)) for b0 in np.eye(m)]
                        for a0 in np.eye(m)])
    swap = blocks.transpose(1, 2, 0, 3).reshape(m*d, m*d)
    assert np.linalg.norm(swap, 2) <= 1+1e-9
    Z = blocks.transpose(0, 2, 1, 3).reshape(m*d, m*d)
    tr = Z.reshape(m, d, m, d).transpose(0, 3, 2, 1).reshape(m*d, m*d)
    close(tr, swap.T)
    d0 = int(np.log2(m)) if simple else n
    cheb = np.cosh(d0*np.arccosh(max(1., (1+3*t)/2)))
    assert F <= cheb/m+1e-9
    if simple and m == 2:
        close(F, cheb/m)
    return F


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    rng = np.random.default_rng(5843)
    states, codes = 0, 0
    for n, t in product((1, 2, 3), (2/3, TARGET, .8)):
        d = 2**n
        zero = np.eye(d)[:, :1]
        cat = zero+np.eye(d)[:, -1:]
        pure = random_complex(rng, d, 1)
        mixed = random_complex(rng, d, 2)
        sep = np.column_stack([tensor(random_complex(rng, 2) for _ in range(n)).ravel()
                               for _ in range(3)])
        for x in (zero, cat, pure, mixed, sep):
            a, ort, h = test_state(rng, n, t, x, x is zero or x is sep)
            states += 1
            if x is zero:
                _, degree, _ = words(n)
                for j in range(1, n+1):
                    m = ort[:, degree <= j]
                    close(np.linalg.eigvalsh(m.conj().T@(np.exp(-h)[:, None]*m))[-1],
                          ((1+t)/(1-t))**j)
        for m in range(2, min(4, d)+1):
            code(rng, n, m, t)
            codes += 1
            if m in (2, 4):
                code(rng, n, m, t, simple=True)
                codes += 1
    for n, m in [(1, 2), (2, 4)]:
        assert code(rng, n, m, .98, simple=True) > .96
        codes += 1
    print(f"{states} purifications and {codes} complete codes passed.")
    print("Both local spectra, moment and projection bounds, energies and Bell scores passed.")


if __name__ == '__main__':
    main()
