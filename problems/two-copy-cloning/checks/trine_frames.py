#!/usr/bin/env python3
"""Numerical regression checks for the quaternion representation.

The three-cycle polynomial check uses trine_game.py. Here we substitute
complex matrices and evaluate actual Bell projections on physical states.
The finite tests do not establish dimension-independent bounds.
"""
from itertools import product
import numpy as np

I = np.eye(2)
BITS = range(2)
Z4 = range(4)
SIGN = np.array([1, -1, -1, -1])
BASIS = np.stack([I, -1j*np.array([[0, 1], [1, 0]]),
                  np.array([[0, -1], [1, 0]]), -1j*np.diag([1, -1])])


def close(x, y):
    np.testing.assert_allclose(x, y, atol=1e-9, rtol=1e-9)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def star(x):
    return np.swapaxes(x.conj(), -1, -2)


def dot(x, y):
    return np.vdot(x, y).real


def norm(x):
    return dot(x, x)


def pair(x, y):
    z = np.zeros((len(x)+len(y),)*2, complex)
    z[:len(x), :len(x)] = x
    z[len(x):, len(x):] = y
    return z


def herm(x):
    return (x + star(x))/2


def off(x, y):
    z = np.zeros((sum(x.shape),)*2, complex)
    z[:len(x), len(x):] = x
    z[len(x):, :len(x)] = y
    return z


def frame(u, basis=BASIS):
    return u @ np.kron(basis, np.eye(len(u)//2)) @ star(u)


def tomap(f, g, x):
    return sum(f @ x @ star(g))/4


def expect(p, x):
    return tomap(p, p, x)


def reflect(p, q, x):
    return x - 2*tomap(p, q, x)


def spectral(x, fun):
    y, v = np.linalg.eigh(herm(x))
    return (v * fun(y)) @ star(v)


def support(x):
    return spectral(x, lambda v: (v > 1.e-9).astype(float))


def invroot(x):
    return spectral(x, lambda v: (v > 1.e-9)/np.sqrt(np.maximum(v, 1.e-9)))


def endpoint(n):
    return np.eye(n).reshape(2, 2, n//4, n).swapaxes(2, 3)


def arms(p, q, w):
    return sum(w @ star(p))/2, sum(w @ q)/2


def columns(u):
    return u.reshape(len(u), 2, -1).swapaxes(0, 1)


def physical(gates, inputs):
    a, b, c, d = map(columns, gates)
    u, x, y, v = inputs
    e, f = endpoint(len(u)*4), endpoint(4*v.shape[1])
    h = np.array([[a[i] @ x @ star(b[j]) for j in BITS] for i in BITS])
    k = np.array([[c[j] @ y @ star(d[i]) for j in BITS] for i in BITS])
    return np.stack([e @ u, h, k, v @ star(f)])/2


def single(y, gate, site, right):
    # Conjugated Bob coefficient convention.
    if right:
        return star(single(star(y), gate, site, False))
    if site:
        return single(y.swapaxes(0, 1), gate, 0, False).swapaxes(0, 1)
    a = columns(gate)
    return a[:, None] @ sum(star(a[i]) @ y[i] for i in BITS)[None]/2


def test_projectors(gates, inputs, s, agree):
    a, b, c, d = gates
    for u in gates:
        close(star(u) @ u, np.eye(len(u)))
    ia, ib = np.eye(len(a)), np.eye(len(b))
    mixed = [(a, 0, False), (c, 1, False)]
    other = [(b, 1, True), (d, 0, True)]
    def swap(u):
        return u.reshape(2, 2, -1, len(u)).swapaxes(0, 1).reshape(u.shape)
    tests = [((ia, 0, False), (swap(ia), 1, False)),
             (mixed[0], other[0]), (mixed[1], other[1]),
             ((ib, 0, True), (swap(ib), 1, True))]
    h = physical(gates, inputs)
    for (t, l), v, x in zip(tests, h, inputs):
        close(single(v, *t), v)
        close(single(v, *l), v)
        close(norm(v), norm(x))
    def project(v, j):
        t, l = tests[j]
        return single(single(v, *t), *l)
    y = sum(h)
    t = 2/s
    e = 1+16/(s-1-t)
    p = (4+s)/(2*(8+s+e))
    q = .5-p
    w = (4+s)*q/4
    powers = [p, q, q, p]
    form = norm(y)/sum(norm(v)/p0 for v, p0 in zip(h, powers))
    actual = sum(p0*norm(project(y, j)) for j, p0 in enumerate(powers))/norm(y)
    require(actual+1.e-10 >= form, "weighted Cauchy")
    if agree is not None:
        for l, r in zip(mixed, other):
            x0, x3 = single(h[0], *r), single(h[3], *l)
            close(single(x0, *l), x0)
            close(single(x3, *r), x3)
            if agree:
                close(x0, x3)
            else:
                require(norm(x0-x3) > .01, "disagreement missing")
        if agree:
            close(actual, w)
            close(form, w)
            for j in Z4:
                close(powers[j]*project(y, j), w*h[j])
        else:
            require(form > w+.002, "weighted separation")
    return form, actual, w


def forward(gates, inputs, s):
    a, b, c, d = gates
    u, x, y, v = inputs
    p = np.stack([pair(r, t) for r, t in zip(frame(a), frame(b))])
    q = np.stack([pair(r, t) for r, t in zip(frame(c, BASIS.conj()),
                                             frame(d, BASIS.conj()))])
    h = a @ np.kron(I, x) @ star(b)
    k = c @ np.kron(I, y) @ star(d)
    h = off(h, star(h))
    k = off(k, star(k))
    ea = endpoint(len(a)).trace(axis1=0, axis2=1)
    eb = endpoint(len(b)).trace(axis1=0, axis2=1)
    z = off(ea @ u, eb @ star(v))
    w = np.stack([pair(np.kron(r, np.eye(len(a)//2)),
                       np.kron(np.kron(I, r), np.eye(len(b)//4))) @ z
                  for r in BASIS])
    sign = SIGN[:, None, None]
    D = p @ h + sign*(q @ k) + w + sign*star(w)
    phys = sum(physical(gates, inputs))
    close(D[:, :len(a), len(a):], 2*np.einsum('kij,ijab->kab', BASIS, phys))
    close(norm(D), 16*norm(phys))
    close(norm(h), 4*norm(x))
    close(norm(k), 4*norm(y))
    close(norm(z), 2*(norm(u)+norm(v)))
    m, n = arms(p, q, w)
    rho = star(z) @ z
    alpha, beta = expect(p, rho), expect(q, rho)
    close(star(m) @ n, reflect(p, q, rho)/2)
    close(star(m) @ m, alpha)
    close(star(n) @ n, beta)
    c0 = sum(SIGN[j]*dot(w[j], star(w[j])) for j in Z4)
    require(c0 <= norm(z)+1.e-8, "endpoint")
    L = reflect(p, q, p[0])
    close(expect(p, L @ k), expect(p, k @ star(L)))
    e = 1+16/(s-1-2/s)
    close(norm(D) - (4+s)*(norm(h)+norm(k)) - 2*(4+e)*norm(z),
          -s*(norm(h)+norm(k)) + 4*dot(h, L @ k)
          + 8*(dot(h, m)+dot(k, n)) - 2*(e*norm(z)-c0))
    for j, f, R, S, A, B in [(p, q, m, n, alpha, beta),
                              (q, p, n, m, beta, alpha)]:
        out = dot(support(R @ star(R)), S @ star(S))
        close(out, norm(invroot(A) @ rho)/4)
        require(4*out*dot(support(rho), A)+1.e-8 >= norm(z)**2, "support")
        close(expect(j, reflect(j, f, invroot(A) @ star(R) @ S)),
              invroot(A) @ A/2)
        # Test the estimate with both errors allowed. Use the support itself
        # for the comparison partial isometry, then test a phase on its range.
        scale = norm(z)**.5
        U = R @ invroot(A)
        for V in [support(A), 1j*support(A)]:
            mu = min(1., norm(star(V) @ R)/norm(z))
            nu = min(1., norm(star(V) @ S)/norm(z))
            gain = min(nu**.5, .5+norm(star(V-U) @ S)**.5/scale)
            t = 2/s
            test = (mu**.5+t*gain)**2 + ((1-mu)**.5+t*(1-nu)**.5)**2
            value = norm(herm(expect(j, R+t*reflect(j, f, S))))/norm(z)
            require(value <= test+1.e-8, "perturbed one-sided bound")
    return h, k, m, n, c0


def random_unitary(rng, n):
    return np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]


def test_direct(rng, n, k):
    gates = [random_unitary(rng, j) for j in [4*n, 4*k, 4*n, 4*k]]
    inputs = tuple(rng.normal(size=shape)+1j*rng.normal(size=shape)
                   for shape in [(n, 4*k), (2*n, 2*k), (2*n, 2*k), (4*n, k)])
    s = 5.125
    forward(gates, inputs, s)
    q, a, _ = test_projectors(gates, inputs, s, None)
    print("Rectangular", 4*n, 4*k, "quotient", q, "score", a)


def reverse(c, d, rho, m, n, h, k, s, agree):
    p = frame(c)
    q = frame(d, BASIS.conj())
    size = len(c)
    f = size//4
    root = spectral(rho, lambda v: np.sqrt(np.where(v > 1.e-9, v, 0.)))
    w0 = np.linalg.eigh(rho)[1][:, -f:]
    u0 = star(w0) @ root/np.sqrt(2.)
    b = frame(np.eye(size))
    raw = b @ endpoint(size).trace(axis1=0, axis2=1) @ u0
    old = np.hstack(arms(p, q, raw))
    new = np.hstack([m, n])
    close(star(old) @ old, star(new) @ new)
    l, _, r = np.linalg.svd(new @ star(old))
    u = l @ r
    close(u @ old, new)
    actual_w = u @ raw
    for i, j in product(Z4, repeat=2):
        close(star(actual_w[i]) @ actual_w[j], (i == j)*rho)
    x = star(c) @ h @ c
    y = star(d) @ k @ d
    mid = size//2
    x, y = x[:mid, :mid], y[:mid, :mid]
    close(c @ np.kron(I, x) @ star(c), h)
    close(d @ np.kron(I, y) @ star(d), k)
    swap = np.eye(size).reshape(2, 2, f, size).swapaxes(0, 1).reshape(size, size)
    a, t = star(u) @ c, star(u) @ d
    gates = a, swap @ a, t, swap @ t
    inputs = u0 @ u @ swap, x, y, star(u0 @ u)
    ht, kt, mt, nt, c0 = forward(gates, inputs, s)
    g = pair(u, u @ swap)
    for matrix, target in zip((ht, kt, mt, nt), (h, k, m, n)):
        close(g @ matrix @ star(g), off(target, target))
    close(c0, 2.)
    form, actual, w = test_projectors(gates, inputs, s, agree)
    print("Reverse", size, "s", s, "quotient", form, "score", actual, "comparison", w)
    return gates, inputs, form, actual


def separation():
    p = np.eye(8)
    q = np.kron(BASIS[2], np.eye(4))
    P = np.diag([1., 0., 0., 0.]*2)
    v = np.roll(P, 1, axis=0)
    m, n = ((sign*np.sqrt(3.)*P+v)/np.sqrt(8.) for sign in (1., -1.))
    s = 3.
    h, k = ((sign*2*np.sqrt(3.)*P/(s-2)+(v+star(v))/(s+2))/np.sqrt(2.)
            for sign in (1., -1.))
    gates, inputs, form, actual = reverse(p, q, P/2, m, n, h, k, s, False)
    close(form, 303331/487488)
    close(actual, 304549/489408)
    a, b, c, d = gates
    terms = physical(gates, inputs)
    def swap(u):
        return u.reshape(2, 2, 2, 8).swapaxes(0, 1).reshape(8, 8)
    tests = [((p, 0, False), (swap(p), 1, False)),
             ((a, 0, False), (b, 1, True)), ((c, 1, False), (d, 0, True)),
             ((p, 0, True), (swap(p), 1, True))]
    for i, (first, second) in enumerate(tests):
        z = single(single(sum(terms), *first), *second)
        factor = 5+12/(s-2)+2/(s+2) if i in (0, 3) else 4+s
        close(z, terms[i]*factor/4)


def triples(a, b):
    return np.array([a, -.5*a+.75**.5*b, -.5*a-.75**.5*b])


def repeated(s):
    # Two copies of the same trine with imaginary mixing, one sharing
    # a direction, and an adjoint pair of non-imaginary trines.
    e, f, g, j = np.eye(4)
    a = triples(f, g)
    b = triples(f, j)
    c = triples(.6*e+.8*g, .8*f+.6*j)
    points = np.vstack([a, a, b, c, c*SIGN[None]])
    sign = np.kron(np.array([[.6, .8j], [-.8j, -.6]]), np.eye(3))
    mixing = pair(pair(sign, np.eye(3)),
                  np.kron(np.array([[0, 1j], [-1j, 0]]), np.eye(3)))
    n = len(points)
    v = np.einsum('ja,abk,jl->bjkl', points, BASIS, np.eye(n)).reshape(2*n, 2*n)
    p = frame(np.eye(2*n))
    q = frame(v)
    L = sum(p @ q)/2
    close(L @ star(L), p[0])
    S = np.kron(np.eye(2*n//3), np.ones((3, 3))/3)
    S1 = v @ S @ star(v)
    C = p[0]-S-S1
    close(C @ C, C)
    G = np.kron(I, mixing)
    G1 = G @ L
    for R, H, arm in [(G, S, p), (G1, S1, q)]:
        close(arm @ R, R @ arm)
        close(H @ R, R @ H)
        close(star(R), R)
    sigma = 1/(4*(n//3))
    z = np.zeros((2*n//3,)*2)
    # Extend the physical spaces to 4 rank(rho).
    rho = pair(2*sigma*C, z)
    t, den = 2/s, (s-1-2/s)/4
    mats = []
    for U, P in [(G, S), (G1, S1)]:
        mats.append(pair(np.sqrt(sigma)*U @ (p[0]-P), z))
        mats.append(pair(np.sqrt(sigma)*U @ (p[0]-(1-t)*P)/den, z))
    m, H, r, T = mats
    # Pauli y intertwines the conjugated and the original quaternion bases.
    basis = pair(np.kron(BASIS[2], np.eye(n)),
                 np.kron(BASIS[2], np.eye(n//3)))
    # Exchange (spin, all labels) for (spin, occupied) plus (spin, padding).
    order = np.arange(2*n+len(z)).reshape(2, -1)
    idx = np.concatenate((order[:, :n].ravel(), order[:, n:].ravel()))
    shuffle = np.eye(len(idx))[idx]
    change = pair(v, np.eye(len(z))) @ basis @ shuffle
    close(frame(shuffle)[:, :2*n, :2*n], p)
    close(frame(change, BASIS.conj())[:, :2*n, :2*n], q)
    reverse(shuffle, change, rho, m, r, H, T, s, True)


def main():
    rng = np.random.default_rng(78191)
    for n, k in [(1, 1), (1, 2), (3, 2)]:
        test_direct(rng, n, k)
    separation()
    for s in [2.2, 5.197042499290087, 17.]:
        repeated(s)
    print("Complex and weighted physical checks passed")


if __name__ == "__main__":
    main()
