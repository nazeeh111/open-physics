"""Direct finite-dimensional checks with a fixed seed. Requires NumPy."""

from itertools import combinations
from math import log, sqrt

import numpy as np

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

rng = np.random.default_rng(20270101)
tol = 3e-10
I = np.eye(2)
bell = I.reshape(-1) / sqrt(2)
paulis = (np.array([[0, 1], [1, 0]]),
          np.array([[0, -1j], [1j, 0]]),
          np.diag([1, -1]))


def adj(x):
    return x.conj().T


def rand(*shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def unit(x):
    return x / np.linalg.norm(x)


def iso(rows, cols):
    return np.linalg.qr(rand(rows, cols))[0]


def close(x, y):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def sqnorm(x):
    return np.vdot(x, x).real


def kron(*xs):
    a = 1
    for x in xs:
        a = np.kron(a, x)
    return a


def posfun(x, f):
    w, v = np.linalg.eigh(x)
    return (v * f(np.maximum(0, w))) @ adj(v)


def entropy(x):
    w = np.linalg.eigvalsh(x)
    w = w[w > 1e-13]
    return -w @ np.log(w)


def relative(x, sigma):
    return -entropy(x) - np.trace(x @ posfun(sigma, np.log)).real


def local(z, m, *axes):
    """Apply m to the grouped input axes in the order supplied."""
    front = tuple(range(len(axes)))
    t = np.moveaxis(z, axes, front)
    nout = len(m)
    shape = t.shape
    assert nout == m.shape[1] == np.prod(shape[:len(axes)])
    v = (m @ t.reshape(nout, -1)).reshape(shape)
    return np.moveaxis(v, front, axes)


def marginal(psi, axes):
    t = np.moveaxis(psi, axes, tuple(range(len(axes))))
    x = t.reshape(int(np.prod(t.shape[:len(axes)])), -1)
    return x @ adj(x)


def compressed(x, n, i, root):
    """Orthogonal projection of x onto a prescribed local matrix factor."""
    b = len(root)
    t = np.moveaxis(x.reshape((b,)*(2*n)), (i, n+i), (0, 1))
    v = root.reshape(-1)
    y = np.outer(v, v.conj() @ t.reshape(b*b, -1)).reshape(t.shape)
    return np.moveaxis(y, (0, 1), (i, n+i)).reshape(x.shape)


def check_channels():
    count = 0
    for a, b, e, n in [(2, 2, 4, 3), (2, 2, 5, 3),
                       (2, 3, 6, 2), (3, 2, 8, 2)]:
        for k in range(n+1):
            V = iso(b * e, a)
            v = V.reshape(b, e, a)
            G = sqrt(b) * v.transpose(1, 2, 0).reshape(e, a*b)
            J = np.einsum("bei,cej->ibjc", v, v.conj()).reshape(a*b, a*b)
            close(adj(G) @ G, b * J.T)
            P = V @ adj(V)
            close(np.trace(P.reshape(b, e, b, e), axis1=0, axis2=2), G @ adj(G)/b)
            # Extend the inverse by independent coordinates for excess space.
            blocks = (e + b - 1)//b
            T = np.zeros((blocks*b, e), dtype=complex)
            T[:a*b] = np.linalg.pinv(G)
            if e > a*b:
                T[a*b:e] = adj(np.linalg.svd(G, full_matrices=True)[0][:, a*b:])
            close(T @ G, np.eye(blocks*b, a*b))
            assert np.linalg.matrix_rank(T) == e
            # Superpose every outcome sector below the cutoff, with entangled
            # coefficients drawn before projection.
            psi = np.zeros((b,)*n+(e,)*n, dtype=complex)
            for order in range(k+1):
                for S in combinations(range(n), order):
                    z = rand(*psi.shape)
                    for i in range(n):
                        z = local(z, np.eye(b*e)-P if i in S else P, i, n+i)
                    psi += z
            psi = unit(psi)
            contractions = [np.einsum("a,afe->fe", unit(rand(blocks)).conj(),
                                      T.reshape(blocks, b, e)) for _ in range(n)]
            x = unit(psi.reshape(b**n, e**n) @ kron(*contractions).T)
            assert np.linalg.matrix_rank(x, tol) >= b**(n-k)
            for S in combinations(range(n), k+1):
                y = x
                for i in S:
                    y = y - compressed(y, n, i, np.eye(b)/sqrt(b))
                close(y, np.zeros_like(y))
            count += 1
    print(f"{count} full-rank channel and cutoff tests passed.")


def clone():
    return np.array([[((b == u and c == f) + (c == u and b == f))/sqrt(6)
                      for u in range(2)] for b in range(2)
                     for c in range(2) for f in range(2)])


V = clone()
P = V @ adj(V)
Q = np.eye(8)-P


def epsilon(psi, n):
    return np.array([sqnorm(local(psi, Q, i, n+i)) for i in range(n)])


def check_equality():
    for n in (1, 2, 3):
        for k in range(n+1):
            d, r = 2**k, 2**(n-k)
            u = unit(rand(r))
            ground = (kron(*([V]*(n-k))) @ u if n > k else u)
            g = ground.reshape((2, 4)*(n-k))
            g = g.transpose(tuple(range(0, 2*(n-k), 2)) +
                            tuple(range(1, 2*(n-k), 2))).reshape(r, -1)
            y = np.kron(kron(*([bell]*k)), g)
            # A common environment and a random unitary on the logical sites.
            W = iso(d, d)
            words = [np.kron(W[:, j:j+1], y) for j in range(d)]
            close(sum(x @ adj(x) for x in words)/d, np.kron(np.eye(d)/d, g @ adj(g)))
            for j, x in enumerate(words):
                for l, z in enumerate(words):
                    close(adj(x) @ z, (j == l)*(adj(y) @ y))
                psi = x.reshape((2,)*n+(4,)*n)
                close(epsilon(psi, n), [.25]*k+[0.]*(n-k))
                high = psi
                for i in range(k):
                    high = local(high, Q, i, n+i)
                close(sqnorm(high), (1/4)**k)
            close(entropy(sum(x @ adj(x) for x in words)/d)
                  - entropy(adj(y) @ y), log(d))
    print("9 saturating codes passed, including the probability of k failures.")


def check_soft():
    count = 0
    for n, d, r in [(2, 2, 2), (3, 2, 3), (3, 4, 2), (3, 2, 4)]:
        m = 2**n
        for profile in ("flat", "near", "tiny", "general"):
            p = {"flat": np.ones(r), "near": np.linspace(.97, 1.03, r),
                 "tiny": np.array([1e-8]+[1.]*(r-1)),
                 "general": rng.uniform(.06, 1, r)}[profile]
            p = p / p.sum()
            W = iso(m, d*r)
            E = iso(4**n, r)
            words = [(W[:, a*r:(a+1)*r] * np.sqrt(p)) @ adj(E) for a in range(d)]
            A = [(W[:, a*r:(a+1)*r] * np.sqrt(p)) @ adj(W[:, a*r:(a+1)*r])
                 for a in range(d)]
            psi = [x.reshape((2,)*n+(4,)*n) for x in words]
            costs = np.array([epsilon(y, n) for y in psi])
            for a, x in enumerate(words):
                rho = x @ adj(x)
                close(A[a] @ A[a], rho)
                out = np.eye(m) - W[:, a*r:(a+1)*r] @ adj(W[:, a*r:(a+1)*r])
                for i in range(n):
                    leak = sum(sqnorm(out @ local(psi[a], U, i).reshape(x.shape))
                               for U in paulis)
                    assert leak <= 16*costs[a, i]+tol
            eps = costs.sum()/d
            pg = 0.
            for y in psi:
                for i in range(n):
                    y = local(y, P, i, n+i)
                pg += sqnorm(y)/d
            assert (d-1)/(2*d) <= 1-pg+tol <= eps+2*tol
            assert r*p.min()*log(m/r) <= 8*eps+tol
            nu = 1 - np.sqrt(p).sum()**2/r
            assert log(m) + p @ np.log(p) <= 8*eps+2*n*nu+tol
            gamma = sum(x @ adj(x) for x in words)/d
            close(entropy(gamma), log(d)-p @ np.log(p))
            root = sum(A)/sqrt(d)
            close(root @ root, gamma)
            S, total, varied, projected, corr = [], 0, 0, 0, 0
            for i in range(n):
                u = (.12, .26, .5)[i]
                B = iso(2, 2)
                sigma = (B * [u, 1-u]) @ adj(B)
                sr = posfun(sigma, np.sqrt)
                S.append(sigma)
                h = sqnorm(root - compressed(root, n, i, sr))
                avg = sum(sqnorm(a-compressed(a, n, i, sr)) for a in A)/d
                assert -tol <= avg-h <= 4*costs[:, i].mean()+tol
                total += h
                varied += avg
                local_g = root.reshape((2,)*n+(m,))
                gi = marginal(local_g, (i,))
                gj = marginal(local_g, tuple(j for j in range(n) if j != i))
                corr += entropy(gi) + entropy(gj)-entropy(gamma)
                t = sum(marginal(y, (i, n+i)) for y in psi)/d
                v = P @ t @ P
                s = np.trace(v.reshape(2,4,2,4), axis1=1, axis2=3)/np.trace(v)
                assert np.linalg.eigvalsh(s).min() >= 1/6-tol
                projected += sqnorm(root - compressed(root, n, i, posfun(s, np.sqrt)))
            C = log(.88/.12)/.76
            assert log(d)+relative(gamma, kron(*S)) <= C*varied+tol
            assert varied <= total+4*eps+tol
            assert projected <= (sqrt(max(corr, 0))+sqrt(2*eps))**2+tol
            count += 1
    print(f"{count} soft code and receiver correlation tests passed.")


def check_product():
    # Perturb a fixed product vacuum by coherent sums of orthogonal excitations.
    count = 0
    for n in (1, 2, 3):
        shape = (2,)*n+(4,)*n
        blank = [V @ unit(rand(2)) for _ in range(n)]
        def expand(vectors):
            t = kron(*vectors).reshape((2, 4)*n)
            return t.transpose(tuple(range(0, 2*n, 2))+tuple(range(1, 2*n, 2)))
        vacuum = expand(blank)
        for eps in (0., 1e-5, .07, 1.):
            ensemble = []
            for _ in range(5):
                excitation = np.zeros(shape, dtype=complex)
                for i in range(n):
                    u = blank[i]
                    z = (np.eye(8)-np.outer(u, u.conj())) @ rand(8)
                    excitation += expand(blank[:i]+[z]+blank[i+1:])
                ensemble.append(sqrt(1-eps)*vacuum+sqrt(eps)*unit(excitation))
            sigmas, bound = [], 0.
            for i in range(n):
                local_state = sum(marginal(x, (i, n+i)) for x in ensemble)/len(ensemble)
                eig, vec = np.linalg.eigh(adj(V) @ local_state @ V)
                v = V @ vec[:, -1]
                sigma = marginal(v.reshape(2, 4), (0,))
                close(np.linalg.eigvalsh(sigma), [1/6, 5/6])
                bound += 1-eig[-1]
                sigmas.append(sigma)
            assert bound <= eps+tol
            xs = [x.reshape(2**n, 4**n) for x in ensemble]
            rho = sum(x @ adj(x) for x in xs)/len(xs)
            env = sum(adj(x) @ x for x in xs)/len(xs)
            delta = entropy(rho)-entropy(env)
            cost = sum(relative(x @ adj(x), kron(*sigmas)) for x in xs)/len(xs)
            assert delta <= cost+tol and cost <= 3*log(5)*bound+tol
            count += 1
    print(f"{count} mixed ensembles near product vectors passed.")


def check_lsi():
    # Swapping a nonuniform binary law gives a sharp positive-order test.
    for u in (1/6, .025, .33, .48):
        c = log((1-u)/u)/(1-2*u)
        p, q = np.diag([u, 1-u]), np.diag([1-u, u])
        close(relative(q, p), c * (1-2*u)**2)
        assert relative(q, p) > (c-.001)*(1-2*u)**2
    for _ in range(18):
        n = 3
        ps = rng.uniform(.03, .48, n)
        sigmas = []
        for u in ps:
            U = iso(2,2)
            sigmas.append((U * [u, 1-u]) @ adj(U))
        x = unit(rand(2**n, rng.integers(1, 11)))
        rho = x @ adj(x)
        root = posfun(rho, np.sqrt)
        h = sum(sqnorm(root-compressed(root, n, i, posfun(s, np.sqrt)))
                for i, s in enumerate(sigmas))
        c = max(log((1-u)/u)/(1-2*u) for u in ps)
        assert relative(rho, kron(*sigmas)) <= c*h+tol
    print("4 sharp binary and 18 tensor logarithmic Sobolev tests passed.")


if __name__ == "__main__":
    check_channels()
    check_equality()
    check_soft()
    check_product()
    check_lsi()
