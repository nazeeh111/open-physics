"""Exact controls for Conditional curvature and separated Wilson observations.

The finite models check identities used in the proof. They do not supply
the action, posterior, phase or large-distance estimates.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

rng = Random(3648991)
directions = range(4)
planes = list(combinations(directions, 2))


def shifted(x, i, distance, n):
    return x[:i] + ((x[i] + distance) % n,) + x[i+1:]


def curl(A, x, u, v, M, n):
    return (A[x, u] + A[shifted(x, u, M, n), v]
            - A[shifted(x, v, M, n), u] - A[x, v])


def staggered():
    # The parent step is one on a 6^4 periodic grid.
    # Keep the outputs for *every* choice of child grid, not just x=0 mod L.
    n, L = 6, 3
    X = list(product(range(n), repeat=4))
    A = {(x, j): rng.randrange(-40, 40) for x in X for j in directions}
    noise = {(x, j): rng.randrange(-7, 7) for x in X for j in directions}
    weights = [(0, 1), (1, 2), (-1, 2)]
    frame = {x: rng.randrange(-50, 50) for x in X}
    total = sum(t for _, t in weights)
    assert sum(w*z for z, w in weights) == 0
    # Use one direction for the smoothing offsets. The common offsets,
    # their centering and the arbitrary frame are all that is needed.
    B = {}
    for x in X:
        for j in directions:
            B[x, j] = total*(frame[x]-frame[shifted(x, j, L, n)]+noise[x, j])
            for z, w in weights:
                o = shifted(x, 1, z, n)
                B[x, j] += w*sum(A[shifted(o, j, k, n), j] for k in range(L))
    for u, v in planes:
        fine = {x: curl(A, x, u, v, 1, n) for x in X}
        for x in X:
            observed = curl(B, x, u, v, L, n) - total*curl(noise, x, u, v, L, n)
            predicted = sum(w*fine[shifted(shifted(shifted(x, 1, z, n), u, j, n), v, k, n)]
                            for z, w in weights for j in range(L) for k in range(L))
            assert observed == predicted
        for M in (1, 3, 9):
            for i in directions:
                for j in (0, 2, -7):
                    assert sum(w*(j-M*(z*(i == 1)+a*(u == i)+d*(v == i)) +
                                  (M*L-1)//2*int(i in (u, v)))
                               for z, w in weights for a in range(L) for d in range(L)
                               ) == total*L**2*(j+(M-1)//2*int(i in (u, v)))
    print("Centered blocking, frames and noise:", len(X)*len(planes), "curl identities")


def forms():
    # Alternating forms with forward coboundary and its counting transpose.
    # Random two- and three-forms include mixed coordinate components.
    n = 3
    X = list(product(range(n), repeat=4))

    def coords(deg):
        return product(X, combinations(directions, deg))

    def exterior(a, degree):
        return {(x, I): sum((-1)**k * (
            a[shifted(x, j, 1, n), I[:k]+I[k+1:]] - a[x, I[:k]+I[k+1:]])
            for k, j in enumerate(I)) for x, I in coords(degree+1)}

    def adjoint(a, degree):
        result = {k: 0 for k in coords(degree-1)}
        for (x, I), value in a.items():
            for k, j in enumerate(I):
                J = I[:k]+I[k+1:]
                result[shifted(x, j, 1, n), J] += (-1)**k*value
                result[x, J] -= (-1)**k*value
        return result

    def dot(a, b):
        return sum(v*b[k] for k, v in a.items())

    A = {k: rng.randrange(-13, 14) for k in coords(1)}
    C = {k: rng.randrange(-9, 10) for k in coords(2)}
    Z = {k: rng.randrange(-7, 8) for k in coords(3)}
    dA = exterior(A, 1)
    assert not any(exterior(dA, 2).values())
    assert not any(adjoint(adjoint(Z, 3), 2).values())
    assert dot(C, dA) == dot(adjoint(C, 2), A)
    cut = {x: rng.randrange(3) for x in X}
    Zcut = {k: v*cut[k[0]] for k, v in Z.items()}
    assert dot(dA, adjoint(Zcut, 3)) == 0
    # Hodge identity on two-forms, including at the zero frequency.
    op1 = exterior(adjoint(C, 2), 1)
    op2 = adjoint(exterior(C, 2), 3)
    for x, I in coords(2):
        assert op1[x, I]+op2[x, I] == sum(
            2*C[x, I]-C[shifted(x, j, 1, n), I]-C[shifted(x, j, -1, n), I]
            for j in directions)
    print("Coboundaries, localized primitive and Hodge identity:", len(C), "components")


one = (F(1), F(0), F(0), F(0))


def mul(g, h):
    a, x, y, z = g
    b, u, v, w = h
    return (a*b-x*u-y*v-z*w, a*u+x*b+y*w-z*v,
            a*v+y*b+z*u-x*w, a*w+z*b+x*v-y*u)


def inv(g):
    return (g[0], -g[1], -g[2], -g[3])


def quaternion():
    z = [rng.randrange(-7, 8) for _ in range(3)]
    w = sum(t*t for t in z)
    q = (F(1-w, 1+w),) + tuple(F(2*t, 1+w) for t in z)
    assert mul(q, inv(q)) == one
    return q


def tree_exchange():
    # A small gauge-fixed patch has free edge (0,2) and spans 0,1,2.
    # A larger spanning tree contains both inward and outward arcs.
    tree = [(0, 1), (2, 1), (1, 3), (4, 2), (5, 4), (3, 6)]
    patch = (0, 2)
    edges = tree + [patch, (6, 5), (4, 0), (2, 6)]

    def recover(X):
        g = {0: one}
        for a, b in tree:
            if a in g:
                g[b] = mul(g[a], X[a, b])
            else:
                g[a] = mul(g[b], inv(X[a, b]))
            assert mul(mul(g[a], X[a, b]), inv(g[b])) == one
        return g

    for _ in range(8):
        X = {e: quaternion() for e in edges}
        g = recover(X)
        Y = {e: (one if e in tree[:2] else quaternion()) for e in edges}
        assert mul(Y[tree[3]], Y[tree[5]]) != mul(Y[tree[5]], Y[tree[3]])
        old = mul(mul(g[0], X[patch]), inv(g[2]))
        new = quaternion()
        Z = {(a, b): mul(mul(mul(inv(g[a]), Y[a, b]), g[a]), X[a, b])
             for a, b in edges}
        Z[patch] = mul(mul(inv(g[0]), new), g[2])
        # Invert using only the shifted tree and the recorded inputs.
        h = {0: one}
        T = {}
        for a, b in tree:
            if a in h:
                k = mul(mul(inv(h[a]), inv(Y[a, b])), h[a])
                T[a, b] = mul(k, Z[a, b])
                h[b] = mul(h[a], T[a, b])
            else:
                k = mul(mul(inv(h[b]), inv(Y[a, b])), h[b])
                T[a, b] = mul(Z[a, b], k)
                h[a] = mul(h[b], inv(T[a, b]))
        for a, b in edges[len(tree):]:
            T[a, b] = mul(mul(mul(inv(h[a]), inv(Y[a, b])), h[a]), Z[a, b])
        T[patch] = mul(mul(inv(h[0]), old), h[2])
        assert T == X and h == g and recover(Z)[2] == h[2]
    print("Noncommuting SU(2) exchange: both tree orientations, eight exact inverses")


def quadratic_exchange():
    # Gaussian coordinate z has unit variance. The ideal extension is
    # (z, -a*z). The local substitution misses it by (0, delta*z).
    def energy(z, w):
        return (z*z+(w+a*z)**2)/2

    for j in range(1, 43):
        a, delta = F(2*j-7, 6), F(1, j+5)**2
        z, w, u = F(3-j, 17), F(j+1, 12), F(j, 2*j+1)
        y = u-z
        w1 = w+(delta-a)*y
        loss = energy(u, w1)-energy(z, w)-(u*u-z*z)/2
        drift0 = delta*(w+a*z)
        drift1 = delta*(w1+a*u)
        assert loss == drift0*y + delta**2*y**2/2
        assert loss == drift1*y - delta**2*y**2/2
        # A non-Gaussian centrally symmetric finite measure also suffices
        # for the cancellation of the constant and linear terms.
        data = [(i, F(abs(i)+2, 56)) for i in range(-5, 6)]
        mass = sum(p for i, p in data)
        mu = sum(p*i**4 for i, p in data)/mass
        s = sum(p*(i**4-mu)*(1+drift1*(u-i)
                              + (drift1**2-delta**2)*(u-i)**2/2)
                for i, p in data)
        t = (drift1**2-delta**2)*sum(p*(i**4-mu)*i**2 for i, p in data)/2
        assert s == t
    print("Image density sign and simultaneous cancellation: 42 exact examples")


def propagation():
    # Dimensions 21+1. Orthogonal permutations on the first coordinates,
    # feedback from the last with either sign, and no a priori invariant
    # 21-dimensional coordinate slice. Solve the terminal constraint exactly.
    d = 21
    m = F(1, 512)
    e = m*m
    n = 27
    particular = [F((j-7) % 11-4, 9) for j in range(d+1)]
    pivot = [F(j % 5, 3) for j in range(d)] + [F(1)]
    stack = [pivot]
    for i in reversed(range(n)):
        a = ((-1)**i)*e
        f = stack[-1]
        # f[0] = z[1]+a*z[d], f[d] = 2*z[1]+m*z[d].
        zlast = (f[d]-2*f[0])/(m-2*a)
        stack.append([f[d-1], f[0]-a*zlast]+f[1:d-1]+[zlast])
    fast = [F(0)]*d+[F(1)]
    for i in reversed(range(n)):
        a = ((-1)**i)*e
        zlast = (fast[d]-2*fast[0])/(m-2*a)
        fast = [fast[d-1], fast[0]-a*zlast]+fast[1:d-1]+[zlast]
    for index, x in enumerate([particular, fast, stack[-1]]):
        size = max(map(abs, x))
        start = max(map(abs, x[:-1]))
        for i in range(n):
            a = ((-1)**i)*e
            new = [x[1]+a*x[d]]+x[2:d]+[x[0], 2*x[1]+m*x[d]]
            assert abs(max(map(abs, new[:-1]))-max(map(abs, x[:-1]))) <= e*max(map(abs, x))
            if index == 1:
                assert max(map(abs, x[:-1])) <= 2*e*max(map(abs, x))
                assert max(map(abs, new)) <= (m+4*e)*max(map(abs, x))
            if index == 2:
                assert new == stack[n-i-1]
            x = new
        if index == 1:
            assert x == [F(0)]*d+[F(1)]
            assert max(map(abs, x)) <= (m+4*e)**n*size
        else:
            assert abs(max(map(abs, x[:-1]))-start) <= 5*e*n*size
    print("Transport with feedback: 21 visible coordinates, one residual,", n, "steps")


if __name__ == "__main__":
    staggered()
    forms()
    tree_exchange()
    quadratic_exchange()
    propagation()
