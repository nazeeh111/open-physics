#!/usr/bin/env python3
"""Regression tests for retest.tex using complex amplitudes and real inner products.

Run with Python 3.10 or later and NumPy, with assertions enabled. All
comparisons here are floating point. No optimization output is a proof.
"""
from itertools import product
import sys

import numpy as np

rng = np.random.default_rng(323918)


def vec(shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def unitary(n):
    return np.linalg.qr(vec((n, n)))[0]


def norm(x):
    return float(np.linalg.norm(x))


def ip(x, y):
    return float(np.vdot(x, y).real)


def sq(x):
    return ip(x, x)


def close(a, b):
    err = norm(np.asarray(a) - np.asarray(b))
    assert err < 4e-10 * max(1., norm(a), norm(b)), (err, a.shape if hasattr(a, "shape") else a)


def le(a, b):
    assert a <= b + 4e-10 * max(1., abs(a), abs(b)), (a, b)


def params(d):
    q = 1 / d
    lo, hi = 2+q, 2.6
    for _ in range(60):
        g = (lo+hi)/2
        if (g-1)*(g+1-q)*(g-q) < 4*g:
            lo = g
        else:
            hi = g
    beta = (lo+hi)/2
    b = beta-q
    close((beta-1)*(b+1)*b, 4*beta)
    return q, beta, b, (1+q*beta)/4


def proj(d, site, player, matrix):
    # matrix maps the tested digit followed by the environment back to
    # the physical system. The first two axes of a vector are the referee.
    n = len(matrix)
    E = matrix.reshape(n, d, -1).swapaxes(0, 1).reshape(d*n, n//d) / np.sqrt(d)
    def apply(v):
        z = np.moveaxis(v, (site, player+2), (0, 1))
        y = E @ (E.conj().T @ z.reshape(d*n, -1))
        return np.moveaxis(y.reshape(z.shape), (0, 1), (site, player+2))
    return apply


def move(v, d):
    return v.reshape(d, d, -1, len(v)).swapaxes(0, 1).reshape(v.shape)


def tests(d, gates):
    a, m, t, u = gates
    A = np.eye(len(a))
    B = np.eye(len(t))
    directions = [A, move(A, d), a, m, B, move(B, d), u, t]
    return {c: proj(d, j % 2, j//4, x) for j, (c, x) in
            enumerate(zip("HJPMBCUT", directions))}


def compose(G, s, x):
    for k in s[::-1]:
        x = G[k](x)
    return x


def switched(G, d, v):
    for c, j, t, m in ("CJTM", "JCMT", "BHUP", "HBPU"):
        close(d*d*compose(G, c+m+j+c+t+j, v), compose(G, c+t+m+j, v))


# The four averages act on the tested projections as well as the vectors.
moves = [
    ("HJPMBCUT", (0, 1, 2, 3)),
    ("JHMPCBTU", (0, 2, 1, 3)),
    ("BCUTHJPM", (3, 2, 1, 0)),
    ("CBTUJHMP", (3, 1, 2, 0)),
]


def model(d, G, cols, exact=False):
    q, beta, b, benchmark = params(d)
    for h, w in zip(cols, ("HJ", "PT", "MU", "BC")):
        close(compose(G, w, h), h)
    N = sum(map(sq, cols))
    score = sq(sum(cols))/(4*N)
    A = sq(cols[0])+sq(cols[3])
    fac = np.sqrt(2/A)
    a, x, y, z = [fac*np.stack([cols[swap[i]] for _, swap in moves])/2
                  for i in range(4)]
    def apply(label):
        def go(v):
            return np.stack([G[op[label]](e) for e, (op, _) in zip(v, moves)])
        return go
    H, J, P, M, B, C, U, T = map(apply, range(8))
    def X(v):
        return P(T(v))
    def Y(v):
        return U(M(v))
    p, l, r, t = d*T(a), d*P(z), d*U(a), d*M(z)
    for v in (a, z, p, l, r, t):
        close(sq(v), 1.)
    sigma = d*d*ip(a, z)
    close(2*(1-sigma), sq(a-d*d*H(J(z))))
    m = 1 - ip(p, l)
    n = sq(l-T(l))
    close(m, sq(r-t)/2)
    for v in (p-P(p), t-U(t), r-M(r)):
        close(sq(v), n)
    close(sq(X(p-l)), 2*(m-n))
    close(sq(Y(r-t)), 2*(m-n))
    D = d*ip(p, t)
    close(D, d*ip(l, r))
    close(d*ip(p-l, r-t), -2*(D-q))
    c = sq(C(p))
    u, v = d*T(r), d*P(t)
    g, h = b*p+u, b*l+v
    close(H(g), beta*p)
    close(C(h), beta*l)
    close(sq(g), beta**2+1-q*q)
    eta, nu = d*ip(T(l), r), d*ip(P(p), r)
    close(eta, d*ip(P(p), t))
    close(d*ip(X(p-l), r-t), 2*(nu-eta))
    le(abs(eta-D), np.sqrt(n))
    le(abs(nu-q), np.sqrt(n))
    i, j = d*J(M(l)), C(u)
    k = d*C(i)
    w = sq(j)
    close(sq(i), w)
    m0 = d*ip(T(l), M(r))
    close(ip(k, j), m0)
    close(m0, 2*eta-D+d*ip(l-T(l), r-M(r)))
    close(sq(j-k), 2*(w-m0))
    le(sq(k-T(k)), n)
    projection = X((g+h)/2)
    loss = sq(g) - sq(projection)
    miss = g-h-H(g-h)-C(g-h)+H(C(g-h))
    full = beta**2*m+w-q*q*c-2*beta*(eta-q*(1-m))+sq(miss)/2
    close(sq(g-h)/2, full)
    close(loss, full-sq(X(g-h))/4)
    root = np.sqrt(n*max(0., m-n))
    excess_sq = (m-n+d*d*n)/2 + d*root - d*d*sq(X(r-t))/4
    le(0, excess_sq)
    close(sq(X(g-h))/4, (b*b+1)*(m-n)/2+d*d*n/2+d*root+b*(nu-eta)-excess_sq)
    S = loss-q+q*q+(beta-1)*(D-q)
    defect = (w-(2*eta-D-d*n))+sq(miss)/2+excess_sq
    le(0., defect)
    close(S, ((b*b-1)/2-q*q)*m - q*(D-q) + q*q*(1-c) +
          ((b*b+1-d*d)/2-d)*n - d*root - (2*(beta-1)-b)*(eta-D) -
          b*(nu-q) + defect)
    le(m/4-(d*d/2+5*d/2+16/5)*np.sqrt(n)+defect, S)
    def ref(z):
        return d*np.stack([T(z[1]), M(z[0]), P(z[3]), U(z[2])])
    def adj(z):
        return np.stack([X(z[0]+z[2]), Y(z[1]+z[3])])/np.sqrt(2)
    def left(x, y):
        return np.stack([x, y, x, y])/np.sqrt(2)
    Q = np.stack([p, t, l, r])/np.sqrt(2)
    L = left(x, y)
    close(sq(Q), 2.)
    close(sq(L), sq(x)+sq(y))
    close(ref(ref(Q)), Q)
    close(ref(ref(L)), L)
    close(ip(Q, ref(Q)), 2*D)
    close(ip(L, ref(L)), 2*d*ip(x, y))
    close(ip(L, Q), d*ip(x+y, a+z)/2)
    Z = adj(b*Q+ref(Q))
    close(Z[0], projection)
    close(sq(Z), 2*sq(projection))
    close(4*d*N*fac**2*(score-benchmark),
          -ip(L, beta*L-ref(L))+4*ip(L, Q)-2*b-2*q*(1-sigma))
    G1 = (beta-1)*sq(L-2*left(*Z)/((beta-1)*(b+1)))
    G2 = sq((L-ref(L))-2*(Q-ref(Q))/(b+1))/2
    close(4*d*N*fac**2*(score-benchmark),
          -2*q*(1-sigma)-8*S/((beta-1)*(b+1)**2)-G1-G2)
    if exact:
        for h0, w0 in zip(cols, ("HJ", "PT", "MU", "BC")):
            close(compose(G, w0, sum(cols)), 4*benchmark*h0)
        close(score, benchmark)
        close([n, m, S, G1, G2, defect, w, sigma], [0, 0, 0, 0, 0, 0, q, 1])
    return score, n, m, S


def attaining(d):
    _, beta, b, _ = params(d)
    f = np.full((d, d*d), -1)
    good = [i*d+i for i in range(d)]
    low = [k for k in range(d*d) if k not in good][:d-1]
    for r in range(d):
        for i, j in enumerate(good):
            f[r, j] = r*d*d+j
        for l, j in enumerate(low, start=1):
            f[r, j] = ((r-l) % d)*d*d+r*d+(r-l) % d
    f[f < 0] = np.setdiff1d(np.arange(d**3), f)
    a = np.eye(d**3)[:, f.ravel()]
    m = move(a, d)
    G = tests(d, (a, m, m, a))
    x = np.zeros((d, d, d**3, d**3))
    y = np.zeros_like(x)
    g = np.zeros_like(x)
    h = np.zeros_like(x)
    for i, j in product(range(d), repeat=2):
        for k in good+low:
            a1 = f[i, k]
            a2 = np.argmax(m[:, j*d*d+k])
            x[i, j, a1, a2] += (1 if k in good else 1/beta)/d
            y[i, j, a2, a1] += (1 if k in good else 1/beta)/d
        for k in range(d):
            r = i*d*d+j*d+k
            s = k*(d*d+d+1)
            g[i, j, r, s] += 2/(d*b)
            h[i, j, s, r] += 2/(d*b)
    return G, [g, x, y, h]


def main():
    if not __debug__:
        sys.exit("Run without -O")
    for d in (2, 3, 4, 5):
        G, V = attaining(d)
        score, n, m, _ = model(d, G, V, True)
        print(f"Attaining common state at d={d} with quotient {score:.13f}")
        # A phase changes the mismatch but leaves every extra pass intact.
        score, n, m, S = model(d, G, [1j*V[0], *V[1:]])
        close(n, 0.)
        close(m, 1.)
        le(.75*m, S)
    for d, l, r in ((2, 2, 3), (2, 3, 1), (3, 1, 2), (4, 1, 1), (5, 1, 2)):
        n, k = d*d*l, d*d*r
        for i in range(4):
            G = tests(d, [unitary(j) for j in (n, n, k, k)])
            W = [vec((d, d, n, k)) for _ in range(4)]
            switched(G, d, W[0])
            V = [compose(G, s, v) for s, v in zip(("HJ", "PT", "MU", "BC"), W)]
            model(d, G, V)
        print(f"Four complex examples at d={d}, local dimensions {n} and {k}")
    print("Crossed word, loss, both squares, margin and error comparisons passed.")


if __name__ == "__main__":
    main()
