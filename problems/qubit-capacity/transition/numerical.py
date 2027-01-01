"""Optional NumPy reconstruction of the integer directions and ordered products.

The floating point steps have no role in the rational certificate.
The first position maximizes a weighted sum of two squared dual norms.
The two momenta are then constructed by applying the inverse noise matrix.
"""
import numpy as np
from exact import H, W, u, observable, NOISE
from itertools import product
from functools import reduce


def search(q=0.2214486, tail=0.09203931266921422, weight=0.0004156206763040409):
    def basis(sign):
        return np.array([observable(sign, *map(int, row))
                         for row in np.eye(5)*10**6], dtype=float)
    h, w = basis(1), basis(-1)
    blank = np.array([0, 1, 1, 0, 1, 0, 0, tail])
    blank /= np.linalg.norm(blank)

    def channel(a):
        x = np.arange(8)
        for bit in (1, 2, 4):
            y = x ^ bit
            same = ((x[:, None] ^ x) & bit) == 0
            a = np.where(same, (1-2*q/3)*a + 2*q/3*a[y[:, None], y],
                         (1-4*q/3)*a)
        return a

    rho = channel(np.outer(blank, blank))
    def gram(a, b):
        return 2*np.einsum('ij,mki,nkj->mn', rho, a, b)
    g, f = [np.stack([channel(a)@blank for a in group]) for group in (h, w)]
    c, d = gram(h, w), 2*g@f.T
    nq = gram(h, h)-2*g@g.T
    np_ = gram(w, w)-2*f@f.T
    pw = np.linalg.inv(np_)
    e, t = (a@pw@a.T for a in (d, c+d))
    vals, vecs = np.linalg.eigh(nq)
    v = (vecs*vals**(-.5))@vecs.T
    x = v@np.linalg.eigh(v@(e+weight*t)@v)[1][:, -1]
    y = pw@d.T@x
    z = pw@c.T@x
    z -= y*((x@d@z)/(x@d@y))
    def quantize(a, sign):
        a = a * (sign*1.e6/a[2 if sign < 0 else 4])
        return np.rint(a).astype(int)
    return quantize(x, 1), quantize(y, -1), quantize(z, 1)


def physical_pauli_channel(q):
    sigma = [np.eye(2), np.array([[0, 1], [1, 0]]),
             np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    p = [1-q] + [q/3]*3
    kraus = [np.sqrt(np.prod([p[j] for j in indices])) *
             reduce(np.kron, [sigma[j] for j in indices])
             for indices in product(range(4), repeat=3)]
    return lambda X: sum(K@X@K.conj().T for K in kraus)


def exp_i(a):
    values, vectors = np.linalg.eigh(a)
    return (vectors*np.exp(1j*values))@vectors.conj().T


def finite_test(q):
    channel = physical_pauli_channel(q)
    b = np.array(u, float)
    b /= np.linalg.norm(b)
    rho = channel(np.outer(b, b))
    rng = np.random.default_rng(20270101)
    z = rng.standard_normal(8) + 1j*rng.standard_normal(8)
    z -= b*(b@z)
    z /= np.linalg.norm(z)

    # Choose the momentum basis with input commutator D = I.
    A, B = np.array(H, float), 1j*np.array(W, float)
    F = np.concatenate([A, B])
    K = np.array([channel(x)@b for x in F])
    D = (2*K[:2].conj()@K[2:].T).imag
    B = np.einsum('ij,ikl->jkl', np.linalg.inv(D), B)
    F = np.concatenate([A, B])
    K = np.array([channel(x)@b for x in F])
    assert np.allclose(2*K[:2].conj()@K[2:].T, 1j*np.eye(2))
    target = np.array([[np.trace(rho@a@c) for c in F] for a in F])
    out = 2*target.real
    C = 2*target[:2, 2:].imag

    trials, largest, reversed_gap = 0, 0, 0
    for _ in range(8):
        pts = rng.standard_normal((3, 4))*.15
        phase = sum(pts[i, :2]@C@pts[j, 2:] - pts[j, :2]@C@pts[i, 2:]
                    for i in range(3) for j in range(i+1, 3))
        src = pts.sum(axis=0)
        base = np.exp(2j*np.vdot(z, src@K).real-src@out@src/4)
        limit = base*np.exp(-.5j*phase)
        reverse = base*np.exp(.5j*phase)
        errors = []
        for m in [4096, 65536, 1048576]:
            vec = b + z/np.sqrt(m)
            vec /= np.linalg.norm(vec)
            state = channel(np.outer(vec, vec.conj()))
            ops = [exp_i(np.einsum('j,jab->ab', a, F)/np.sqrt(m)) for a in pts]
            observed = np.trace(state@reduce(np.matmul, ops))**m
            errors.append(abs(observed-limit))
            trials += 1
        assert errors[2] < .08*errors[0] + 1e-8
        largest = max(largest, errors[-1])
        reversed_gap = max(reversed_gap, abs(observed-reverse))
    print(q, 'products', trials, 'maximum final error', largest,
          'reverse-phase gap', reversed_gap)
    assert largest < .005 and reversed_gap > .01


if __name__ == '__main__':
    for row, sign, expected in zip(search(), (1, -1, -1), (H[0], W[0], W[1])):
        print(row)
        assert observable(sign, *map(int, row)) == expected
    print('All three rounded directions agree with exact.py.')
    for q in [float(NOISE), .2214485, .24365, .25]:
        finite_test(q)
    print('All 96 ordered products and reversed-phase controls passed.')
