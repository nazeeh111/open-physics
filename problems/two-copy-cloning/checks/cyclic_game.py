#!/usr/bin/env python3
"""Regression tests for the mixed rows, the weighted quotient and stability.

NumPy needed. The two polynomial verification programs use the standard
library only. These examples test conventions, not global optimality.
"""
from fractions import Fraction
from itertools import product
import numpy as np

BITS = range(2)
G = range(4)


def check(x, reason):
    if not x:
        raise ValueError(reason)


def star(X):
    return X.conj().T


def norm(X):
    return np.vdot(X, X).real


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=2e-10, atol=2e-10)


def direct(state, columns):
    # Actual Bell insertion recorded by addresses and coefficient matrices.
    A, B, C, D = columns
    X, Y = state
    return (np.stack([A[i] @ X @ star(B[j]) for i, j in product(BITS, repeat=2)]),
            np.stack([C[j] @ Y @ star(D[i]) for i, j in product(BITS, repeat=2)]))


def exact_strategy():
    # Construct the two full inverse permutation gates. A physical register
    # has slots (first, second, private). All coefficients below are real.
    M = np.eye(8, dtype=np.int64)
    left = np.stack([M[:, [0, 3, 5, 1]], M[:, [4, 7, 2, 6]]])
    right = left.reshape(2, 2, 2, 2, 4).swapaxes(1, 2).reshape(2, 8, 4)
    for gates in (left, right):
        mat = np.hstack(gates)
        check(np.array_equal(mat.T@mat, M), "permutation")
    for a, b in zip(left, right):
        check(np.array_equal(a@a.T, b@b.T), "readout")
    for numerator, den in [(0, 1), (1, 1), (1, 20), (1, 5), (39, 100), (77, 200)]:
        T = np.diag([den, den, numerator, 0])
        F, H = direct((T, T), (left, right, right, left))
        Z0, Z1 = endpoints(F+H)
        check(np.array_equal(np.sum(F*H, axis=(1, 2)),
                             [den**2+2*den*numerator, 0, 0, den**2+2*den*numerator]),
              "mixed terms")
        Z = np.zeros((4, 2, 2), dtype=np.int64)
        Z[0, 0, 0] = Z[3, 1, 1] = 4*den
        check(np.array_equal(Z0, Z) and np.array_equal(Z1, Z), "endpoint terms")
        if 0 < numerator < den:
            t = Fraction(numerator, den)
            s = 2/t
            e = 1+16/(s-1-t)
            p = (4+s)/(2*(8+s+e))
            q = Fraction(1, 2)-p
            w = q*(4+s)/4
            check(p*(4+e)/4 == w, "weighted threshold")
            # The normalized maximizing image is a physical strategy.
            G0 = Z0.astype(object)*Fraction(1, e-1)
            E = M.reshape(4, 2, 8)
            psi = np.stack([F[i]+H[i]+E[i].T@G0.transpose(1, 0, 2).reshape(2, 8)
                            +G0.reshape(8, 2)@E[i] for i in G])
            a = sum(E[i]@psi[i] for i in G)
            b = sum(psi[i]@E[i].T for i in G)
            c = sum(left[i].T@psi[2*i+j]@right[j] for i, j in product(BITS, repeat=2))
            d = sum(right[j].T@psi[2*i+j]@left[i] for i, j in product(BITS, repeat=2))

            def sq(V):
                return sum(x*x for x in V.flat)
            check((p*(sq(a)+sq(b))+q*(sq(c)+sq(d))) == 4*w*sq(psi), "actual score")
            if t == Fraction(1, 5):
                # Sending the raw tuple into the weighted block row rescales
                # the endpoints relative to the mixed terms and must fail.
                endpoints_only = np.asarray(psi-F-H, float)
                other = F+H+np.sqrt(float(p/q))*endpoints_only
                left_score = norm(sum(E[i]@other[i] for i in G))
                right_score = norm(sum(other[i]@E[i].T for i in G))
                f_score = norm(sum(left[i].T@other[2*i+j]@right[j]
                                   for i, j in product(BITS, repeat=2)))
                g_score = norm(sum(right[j].T@other[2*i+j]@left[i]
                                   for i, j in product(BITS, repeat=2)))
                bad = (float(p)*(left_score+right_score)+float(q)*(f_score+g_score))
                bad /= 4*norm(other)
                check(bad < float(w)-0.001, "raw block input was not rejected")
                print("At t = 1/5, raw tuple and corrected score", bad, w)
    print("Integer permutation, overlap polynomial and rational physical scores checked")


def endpoints(H):
    a, b = H.shape[1]//4, H.shape[2]//4
    T = H.reshape(4, 4, a, 4, b)
    return np.einsum("iiajb->jab", T), np.einsum("ijiab->jab", T.transpose(0, 1, 3, 2, 4))


def block(X, Y):
    d, e = X.shape
    f, g = Y.shape
    Z = np.zeros((d+f, e+g), dtype=np.result_type(X, Y))
    Z[:d, :e] = X
    Z[d:, e:] = Y
    return Z


def pairing(X, Y):
    return np.vdot(X, Y).real


def rows(A, reverse):
    d = A.shape[1]//4
    r = [np.zeros((4*d, 4*d), dtype=complex) for _ in range(3)]
    for i in BITS:
        X = A[i].reshape(4, d, 2*d)
        sub = slice(2*i*d, 2*(1+i)*d)
        for tag, l, addr in [(0, i, 3*i), (0, i+2, 3-3*i), (1, 1-i, 1+reverse),
                             (2, 1-i, 2-reverse)]:
            r[tag][d*l:d*(l+1), sub] = X[addr]
    return r


def space(t, a, b):
    # Weighted record pattern as a linear subspace on the eight given rows.
    H = np.zeros((6, 2, 4, 4, 4))
    def addr(m, i, j):
        return 2*j+i if m else 2*i+j
    for m, i, v in product(BITS, repeat=3):
        r = addr(m, i, v)
        for j in BITS:
            H[j, m, r, addr(m, i, j), addr(1-m, v, j)] = 1
        h = 1-i if i == v else 2+2*m+i
        H[h, m, r, addr(m, 1-i, i), addr(1-m, 1-v, v)] = t if i == v else 1
    V = H.reshape(6, -1)
    T = np.stack([a, b])
    m, n = T.shape[2]//4, T.shape[3]//4
    P = T.reshape(2, 4, 4, m, 4, n).swapaxes(3, 4).reshape(-1, m*n)
    return norm(P-V.T@np.linalg.solve(V@V.T, V@P))


def distance(H, t):
    n = H.shape[0]//6
    T = H.reshape(6, n, 6, n).swapaxes(1, 2).copy()
    T[2, 4] = T[4, 2] = 0
    E = np.zeros((6, 6))
    for a in ([0, 5], [1, 3]):
        E[np.ix_(a, a)] = 1
    E[2, 2] = E[4, 4] = t
    D = np.einsum("ij,ijkl->kl", E, T)/norm(E)
    return norm(T-E[:, :, None, None]*D)


def fold(t, data):
    A, B, L, J, X, Y = data
    gates = (A, B, np.stack([A[0], A[1]@L]), np.stack([B[0], B[1]@J]))
    T, S = direct((X, Y), gates)
    a, b = X.shape
    Z0, Z1 = endpoints(T+S)
    R = pairing(T, S)
    D = block(X, L@Y@star(J))
    H = np.zeros((2*(a+b),)*2, complex)
    H[:2*a, 2*a:] = D
    H[2*a:, :2*a] = star(D)

    def U(V):
        n = len(V)
        return np.block([[np.zeros_like(V), np.eye(n)], [V, np.zeros_like(V)]])
    W = block(U(L), U(J))
    Z = H@W
    K = star(W)@Z
    P, Q, E = [block(u, v) for u, v in zip(rows(A, 0), rows(B, 1))]
    V = np.vstack([P, Q, E])
    close(star(V)@V, np.eye(len(H)))
    close(norm(H), 2*(norm(X)+norm(Y)))
    close(pairing(H, K), 2*R)
    F = P@(H+K)+Q@Z+E@star(Z)
    for i in BITS:
        n, m = a//2, b//2
        close(F[i*n:(i+1)*n, 2*a+b*i:2*a+b*(i+1)],
              Z0.transpose(1, 0, 2).reshape(n, 4*m)@B[i])
        close(F[2*a+m*i:2*a+m*(i+1), a*i:a*(i+1)], star(Z1.reshape(4*n, m))@A[i])
    close(norm(F[np.r_[0:a, 2*a:2*a+b]]), norm(Z0)+norm(Z1))
    VV = block(V, V)
    M = VV@np.block([[H, Z], [star(Z), K]])@star(VV)
    d = distance(M, t)
    h = space(t, T, S)
    check(h-1.e-8 <= d <= 2*h+1.e-8, "physical distance")
    s = 2/t
    gamma = (s-1-t)/4
    gap = s*(norm(X)+norm(Y))-2*R-gamma*(norm(Z0)+norm(Z1))/4
    check(gap+1.e-8 >= h/10400, "gap")
    return gap

def error_identity(t, A, B, C, D, X, Y):
    H, G1 = direct((X, Y), (A, B, C, D))
    b0 = 1/t
    gamma = (2*b0-1-t)/4
    Z = endpoints(H+G1)
    score = 2*pairing(H, G1)-2*b0*(norm(X)+norm(Y))+gamma*sum(map(norm, Z))/4
    gain = 0.
    loss = gamma*sum(norm(x-y) for x, y in zip(endpoints(H), endpoints(G1)))/4
    adj = 0.
    for player in BITS:
        pos = {}
        for h, T in enumerate([H, G1]):
            W = T if not player else T.transpose(0, 2, 1)
            a = W.shape[1]//4
            for i in BITS:
                ids = [3*i, 2*i+(1-i), 2*(1-i)+i, 3*(1-i)]
                if h != player:
                    ids = [3*i, 2*(1-i)+i, 2*i+(1-i), 3*(1-i)]
                z = W[3*i].reshape(4, a, -1)
                gain += (1-t)*(norm(z[ids[0]])-norm(z[ids[1]]))/4
                pos[h, i] = z.copy()
                pos[h, i][ids[1]] *= np.sqrt(t)
                pos[h, i][ids[2]] *= np.sqrt(b0)
                for v in BITS:
                    r = 2*i+v if h == player else 2*v+i
                    c = W[r].reshape(4, a, -1)
                    other = W[r ^ (2 if h == player else 1)].reshape(4, a, -1)
                    loss += (gamma*norm(c[ids[0]]-other[ids[2]])+(b0-1)*norm(c[ids[3]]))/4
        for i in BITS:
            adj += norm(pos[0, i]-pos[1, i])/2
    unequal = 2*pairing(H[1:3], G1[1:3])
    close(score, gain+unequal-loss-adj)

    def readout(F, left):
        z = 0.
        for i in BITS:
            U = F[i]
            P = U@star(U)
            T = G1[3*i]
            z += norm(T-P@T) if left else norm(T-T@P)
        return z
    da, db = readout(A, True), readout(B, False)
    r = np.sqrt(da)+np.sqrt(db)
    h = np.sqrt(space(t, H, G1))
    check(unequal <= 3*b0*h*r+1.e-8, "unequal ports")
    check(score <= -h*h/10400 + 24*b0*h*r + 21*b0*r*r + 1.e-8, "stability")


def main():
    exact_strategy()
    rng = np.random.default_rng(17047)

    def random(n, m):
        return rng.standard_normal((n, m))+1j*rng.standard_normal((n, m))

    def unit(n):
        return np.linalg.qr(random(n, n))[0]

    def columns(n):
        return np.stack(np.split(unit(4*n), 2, axis=1))

    for a, b in [(1, 1), (2, 3), (3, 1), (4, 2)]:
        for t in [0.2, 0.3, 2/5.197042499290087, 0.39]:
            A, B = columns(a), columns(b)
            X, Y = random(2*a, 2*b), random(2*a, 2*b)
            L, J = unit(2*a), unit(2*b)
            fold(t, (A, B, L, J, X, Y))
            fold(t, (A, B, L, J, X, np.zeros_like(Y)))
            C, D = columns(a), columns(b)
            error_identity(t, A, B, C, D, X, Y)
            # Vary the two free bases at every bit, preserving the readout.
            P, Q = unit(2*a), unit(2*b)
            left = np.stack([A[0]@P, A[1]@L@P])
            right = np.stack([B[0]@Q, B[1]@J@Q])
            error_identity(t, A, B, left, right, X, star(P)@Y@Q)
    print("32 complex folds and 32 tests of the signed formula and stability passed")


if __name__ == "__main__":
    main()
