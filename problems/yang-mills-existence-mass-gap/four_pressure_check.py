"""Integer checks of trace coefficients at nonflat adjoint backgrounds."""
from itertools import product
from random import Random


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def t(a):
    return list(zip(*a))


def add(*args):
    return [[sum(x) for x in zip(*row)] for row in zip(*args)]


def mul(a, b):
    c = t(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in c] for row in a]


def minus(a, b):
    return [[x-y for x, y in zip(p, q)] for p, q in zip(a, b)]


def comm(a, b):
    return minus(mul(a, b), mul(b, a))


def tr(a, b):
    return sum(x*y for p, q in zip(a, t(b)) for x, y in zip(p, q))


def ad(x):
    n = len(x)
    A = [[0]*n for _ in range(n)]
    for i in range(0, n, 3):
        a, b, c = x[i:i+3]
        A[i][i:i+3] = [0, -c, b]
        A[i+1][i:i+3] = [c, 0, -a]
        A[i+2][i:i+3] = [-b, a, 0]
    return A


def test(dims, rng):
    rotations = ((1, 2, 3), (-2, 1, 3), (1, 3, -2), (3, -2, 1), (3, 1, 2))
    sites = list(product(*(range(d) for d in dims)))
    n = 3*len(sites)
    I = eye(n)
    A, A1, dA, dY, X = [], [], [], [], []
    for i, size in enumerate(dims):
        S = [[0]*n for _ in range(n)]
        x = [rng.randrange(-4, 5) for _ in range(n)]
        for j, site in enumerate(sites):
            nxt = list(site)
            nxt[i] = (nxt[i]+1) % size
            k = sites.index(tuple(nxt))
            for a, u in enumerate(rng.choice(rotations)):
                S[3*j+a][3*k+abs(u)-1] = 1 if u > 0 else -1
        sx = [sum(a*b for a, b in zip(row, x)) for row in S]
        Y = ad([a-b for a, b in zip(x, sx)])
        X.append(ad(x))
        assert mul(Y, S) == comm(X[-1], S)
        D = minus(I, S)
        Z = minus(S, S)
        dD = minus(Z, mul(X[-1], S))
        A.append(mul(t(D), D))
        A1.append(add(mul(t(dD), D), mul(t(D), dD)))
        dA.append(minus(Z, add(mul(X[-1], S), t(mul(X[-1], S)))))
        dY.append(minus(Z, add(mul(Y, S), t(mul(Y, S)))))
        assert A1[-1] == dA[-1]
        # Twice the first orbit correction E=-ad(x)(I+S)/2.
        twoE = minus(Z, mul(X[-1], add(I, S)))
        assert add(mul(t(D), twoE), mul(t(twoE), D)) == add(dA[-1], dA[-1])
    lap = add(*A)
    G = mul(add(I, lap), add(I, lap))
    lhs = 0
    for i in range(4):
        others = [A1[j] for j in range(4) if j != i]
        lhs += tr(G, add(*others, *others, comm(minus(lap, A[i]), X[i])))
    xterm, yterm = tr(G, add(*dA)), tr(G, add(*dY))
    assert lhs == 6*xterm+yterm
    if yterm:
        assert lhs != 6*xterm-yterm
    if xterm:
        assert lhs != 8*xterm+yterm
    return int(xterm != 0), int(yterm != 0)


if __name__ == "__main__":
    rng = Random(250741)
    cases = [test(dims, rng) for dims in ((2, 1, 1, 1), (2, 1, 2, 1),
             (1, 1, 3, 1), (2, 2, 1, 1)) for _ in range(4)]
    a, b = map(sum, zip(*cases))
    assert min(a, b) >= 10
    print(f"{len(cases)} integer traces, {a} dimension and {b} commutator-sign controls")
