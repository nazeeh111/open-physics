"""Numerical checks for one-sided Bell rechecks.

Run with Python 3.10 or later and NumPy. These examples exercise the
matrix proof, including noncommuting projections, varying right supports,
and the transfer from unitary responses. The proof itself is analytic.
"""

from itertools import product

import numpy as np

S = 5.1970424992900875
d, k, g = S/4, 2/S, 4/(S-1)
lam, theta, r = 3/4, 1/5, 4/5
axis = range(4)
cells = list(product(axis, repeat=2))
rng = np.random.default_rng(52724)
total = 0
error = 0.0


def adj(x):
    return x.conj().T


def ip(x, y):
    return float(np.vdot(x, y).real)


def sq(x):
    return ip(x, x)


def mass(x):
    return sum(map(sq, x))


def check(err):
    global total, error
    err = float(err)
    total += 1
    if not np.isfinite(err) or err > 2e-8:
        raise ArithmeticError(err)
    error = max(error, err)


def le(x, y):
    check(x-y)


def same(x, y):
    check(np.max(np.abs(x-y)))


def rand(m, n):
    return rng.normal(size=(m, n)) + 1j*rng.normal(size=(m, n))


def unit(n, size=None):
    h = rand(n, n)
    if size is None:
        return np.linalg.qr(h)[0]
    u, _, v = np.linalg.svd(np.eye(n)+size*h)
    return u@v


def swap(x):
    return [x[4*j+i] for i, j in cells]


def split(u, Q, T, t):
    """One column at a time. Recover the unitaries from the matrices."""
    L = u[:4]
    W = []
    for h, (i, j) in enumerate(cells):
        same(Q[j]@u[h], u[h])
        same(u[h]@adj(u[h]), L[j]@adj(L[j]))
        a, _, b = np.linalg.svd(adj(L[j])@u[h])
        W.append(a@b)
        same(L[j]@W[-1], u[h])
    P, D, avg, a = [], [], [], []
    err, rev = 0., 0.
    for j in axis:
        m = sum(W[j::4])/4
        avg.append(L[j]@m)
        omega = np.eye(len(m))-m@adj(m)
        v, y = np.linalg.eigh(omega)
        y = y[:, v <= t*t]
        P.append(y@adj(y))
        a.append(L[j]@P[j]@m)
        vals, z = np.linalg.eigh(Q[j]@T[j]@Q[j])
        z = Q[j]@z[:, vals <= 1/25]
        D.append(z@adj(z))
        same(D[j]@D[j], D[j])
        le(np.linalg.norm(T[j]@D[j], 2), .2)
        err += mass([T[j]@(x-avg[j]) for x in u[j::4]])
        rev += 4*sq(avg[j]-T[j]@avg[j])
    pi, b, high = [], [], []
    high_loss, low_loss = 0., 0.
    adjusted = []
    for h, (i, j) in enumerate(cells):
        pi.append(adj(W[h])@P[j]@W[h])
        high.append(L[j]@P[j]@W[h])
        rest = u[h]-high[h]
        b.append(D[j]@rest)
        same(high[h]@pi[h], high[h])
        same(b[h]@pi[h], 0)
        same(b[h]@adj(b[h]), b[j]@adj(b[j]))
        high_loss += sq(high[h]-a[j])
        low_loss += sq(b[h]-rest)
        adjusted.append(a[j]+b[h])
    X, E, beta = sum(a), sum(T[j]@a[j] for j in axis), sum(b)/4
    same(ip(X, beta), 0.)
    bm = sq(X)-sq(E)
    b1 = mass([(np.eye(len(X))-T[j])@(a[j]-D[j]@a[j]) for j in axis])
    le(low_loss*t*t, 25*err)
    le(high_loss, err+4*t*t/(1-t*t)*bm)
    same(4*sq(X)+mass(b), mass(u)-low_loss-high_loss)
    same(mass(adjusted), 4*sq(X)+mass(b))
    le(b1+24/25*sq(sum(D)@X), bm)
    return {"a": a, "b": b, "D": D, "pi": pi, "x": X, "e": E, "beta": beta,
            "err": err, "rev": rev, "bm": bm, "b1": b1, "l2": low_loss, "h2": high_loss,
            "adjusted": adjusted}


def pairing(first, second):
    a, b, D, pi = [first[x] for x in ("a", "b", "D", "pi")]
    c, z, J, sig = [second[x] for x in ("a", "b", "D", "pi")]
    X, Y, beta = first["x"], second["x"], first["beta"]
    Zb, hc = mass(b), np.sqrt(second["h2"])
    V = 2*sum(ip(b[h], c[i]) for h, (i, _) in enumerate(cells))
    p = mass([J[i]@b[h] for h, (i, _) in enumerate(cells)])
    q = mass([b[h]-b[h]@sig[4*j+i] for h, (i, j) in enumerate(cells)])
    y0 = mass([c[i]@pi[h] for h, (i, _) in enumerate(cells)])
    x0 = mass([a[j]@sig[4*j+i] for i, j in cells])
    z0 = mass([x-sum(D)@x for x in c])
    le(V, d*Zb-4*d*lam*p+(4*sq(Y)-y0)/(4*d)+3/d*sq(sum(J)@Y))
    le(V, d*Zb+(sq(Y)-z0)/d-d*theta*q-4*d*r*sq(beta-sum(D)@Y/(4*d))
       + 2*theta*np.sqrt(Zb)*hc)
    le(ip(Y, X-sum(D)@X), z0+x0/4+2*np.sqrt(sq(X))*hc)
    for h, (i, j) in enumerate(cells):
        w = z[4*j+i]
        same(ip(b[h], w), ip(J[i]@b[h], w-w@pi[h]))
        same(ip(b[h], w), ip(D[j]@w, b[h]-b[h]@sig[4*j+i]))
    return 2*d*lam*p+d*theta*q/2


def evaluate(P, Q, R, u, v, t):
    Scol, Trow = [sum(P[j::4]) for j in axis], [sum(P[4*i:4*i+4]) for i in axis]
    left, right = split(u, Q, Scol, t), split(swap(v), R, Trow, t)
    X, Y = left["x"], right["x"]
    E, F = left["e"], right["e"]
    dx, jy = sum(left["D"])@X, sum(right["D"])@Y
    U, V = X-Y, E-F
    G = U-V+jy-dx
    beta, delta = left["beta"], right["beta"]
    gam, diff = beta+delta, beta-delta
    M, W = sq(X)+sq(Y), sq(dx)+sq(jy)
    B0, B1, h2, l2, a, b = [left[k0]+right[k0] for k0 in
                             ("bm", "b1", "h2", "l2", "err", "rev")]
    le(np.sqrt(sq(G)), np.sqrt(6*B1)+np.sqrt(2*W)/5)
    Z = mass(left["b"]+right["b"])
    cost = pairing(left, right)+pairing(right, left)
    le(2*ip(left["b"], swap(right["b"])), cost)
    N, N1 = mass(u+v), 4*M+Z
    same(N1, N-h2-l2)
    tp = ip(left["adjusted"], swap(right["adjusted"]))
    le(2*tp, (1+k)*M+d*Z-sq(U)+k*ip(U, V+G)+4*k*W
       - d*r*(sq(gam)+sq(diff))-r*ip(U, diff)+(k+theta)*np.sqrt(N*h2))
    w, p = (sum(u)+sum(v))/4, sum(m@(x+y) for m, x, y in zip(P, u, v, strict=True))
    wp, pp = X+Y+gam, E+F
    le(sq(w-wp), l2/2)
    le(sq(p-pp), 2*a/(t*t))
    same(sq(wp)+sq(pp), 4*M-2*B0-sq(U)-sq(V)-2*ip(U, diff)+sq(gam))
    raw, part = 2*ip(u, v)+g*(sq(w)+sq(p))-d*N, 2*tp+g*(sq(wp)+sq(pp))-d*N1
    le(raw, part+2*np.sqrt(N*h2)+17*np.sqrt(N*a)/t)
    le(part, (k+theta)*np.sqrt(N*h2)-B0/8-(sq(gam)+sq(diff))/512)
    le(b, 8*B0+8*(sq(gam)+sq(diff))+4*l2)
    le(raw+b/4096, 2.6*np.sqrt(N*a)+76*t*t*N+17*np.sqrt(N*a)/t+25*a/(1024*t*t))
    le(raw+b/4096, 56*np.cbrt(N*N*a))
    return a, b, raw, h2, l2


def synthetic():
    """Include incompatible projections and correlated residuals."""
    def generate(pool, size):
        basis = np.eye(16)[:, pool]
        lead = [basis[:, 4*j:4*j+4]@unit(4) for j in axis]
        middle = np.column_stack([x[:, 1:] for x in lead])@unit(12)
        out, data = [], []
        for j in axis:
            y = np.column_stack((lead[(j+1) % 4][:, :1], middle[:, j::4]))
            q = y@rand(4, 6)/16
            out.append(y@adj(y))
            for i in axis:
                t0 = np.eye(6, dtype=complex)
                t0[3:, 3:] = unit(3)
                data.append(q@t0@unit(6, size))
        return out, data

    I = np.eye(16)
    P = [np.diag(e) for e in I]
    results = []
    for size, threshold in ((.01, .3), (.1, .5), (.25, .4)):
        for _ in range(6):
            Q, u = generate(np.arange(16).reshape(4, 4).T.ravel(), size)
            R, v = generate(np.arange(16), size)
            S0 = sum(P[::4])
            if np.linalg.norm(S0@Q[0]-Q[0]@S0) < 1e-5:
                raise ArithmeticError("commuting example")
            results.append(evaluate(P, Q, R, swap(u), v, threshold))
    if max(res[3] for res in results) < 1e-5 or max(res[4] for res in results) < 1e-5:
        raise ArithmeticError("missing one of the two errors")
    print(len(results), "complex examples with incompatible projections")


def wire(bit, alice, dim):
    """A single standard Bell projection on the full three-party space."""
    n = 4*dim*dim
    out = np.zeros((n, n))
    for ref, a, b in product(axis, range(dim), range(dim)):
        if (ref ^ (a if alice else b)) & bit:
            continue
        i = (ref*dim+a)*dim+b
        j = ((ref ^ bit)*dim+(a ^ bit if alice else a))*dim+(b if alice else b ^ bit)
        out[i, i] = out[i, j] = .5
    return out


def physical():
    # Four-dimensional local systems, arbitrary complex unitary responses.
    n = 4
    eye = np.eye(n)
    A, B = [[wire(bit, player, n) for bit in (2, 1)] for player in (True, False)]
    F, H = A[0]@A[1], B[0]@B[1]
    X = np.array([[0, 1], [1, 0]])
    Z = np.diag([1, -1])
    sigma = [np.eye(2), X, 1j*X@Z, Z]
    paulis = [np.kron(x, y) for x in sigma for y in sigma]
    D = [np.kron(np.kron(x, eye), x.conj()) for x in paulis]
    K = [np.kron(x, eye) for x in paulis]
    same(sum(D)/16, H)

    def remove_bob(M):
        return M.reshape(16, n, 16, n)[:, 0, :, 0]

    P = [x@remove_bob(F)@x for x in K]
    for sigma0 in (0., .03, .2, 1.):
        for _ in range(4):
            outcomes, alice = [], []
            for i in range(2):
                da = np.kron(np.kron(eye, unit(n, sigma0)), eye)
                db = np.kron(np.kron(eye, eye), unit(n, sigma0))
                a = adj(da)@A[i]@da
                b = adj(db)@B[1-i]@db
                y = a@b@rand(64, 1)
                outcomes.append(y/np.linalg.norm(y))
                alice.append(remove_bob(a))
            Q = [x@alice[1]@x for x in K[:4]]
            R = [x@alice[0]@x for x in K[::4]]
            u = [(x@outcomes[1]/4).reshape(16, n) for x in D]
            v = [(x@outcomes[0]/4).reshape(16, n) for x in D]
            a, b, raw, _, _ = evaluate(P, Q, R, u, v, .35)
            ma, mb = 0., 0.
            for i, y in enumerate(outcomes):
                ma += sq(A[i]@(y-B[1-i]@y))
                mb += sq(B[1-i]@(y-A[i]@y))
            same(a, ma)
            same(b, mb)
            z = sum(outcomes)
            w, p = sum(u+v)/4, sum(a0@(x+y) for a0, x, y in zip(P, u, v, strict=True))
            same(w.ravel(), (H@z).ravel())
            same(p.ravel(), (4*H@F@z).ravel())
            T0 = (1+d)*ip(z, np.linalg.solve((1+d)*np.eye(64)-F-H, z))-2*(1+d)
            same(T0, raw-4*sq(w-p)/(S*S-1))
    print(16, "physical transfers with the endpoint inverse checked")


if __name__ == "__main__":
    synthetic()
    physical()
    print("Number of checks", total, "maximum observed excess", error)
