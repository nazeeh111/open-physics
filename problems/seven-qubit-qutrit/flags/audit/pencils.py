"""Exact controls for matrix pencils and the full-space obstruction.

These are bivector models, not encoders. No external solver or factorizations.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check(ok, info):
    if not ok:
        raise ArithmeticError(info)


def unit(i, n):
    return tuple(int(j == i) for j in range(n))


def mix(coeff, cols):
    return tuple(sum(x*y for x, y in zip(coeff, row)) for row in zip(*cols))


def null(cols):
    """Right kernel. The input is a list of columns."""
    pivots = {}
    basis = []
    for i, c in enumerate(cols):
        v = list(map(F, c))
        w = list(map(F, unit(i, len(cols))))
        for p, (a, b) in pivots.items():
            t = v[p]
            if t:
                v = [x-t*y for x, y in zip(v, a)]
                w = [x-t*y for x, y in zip(w, b)]
        if any(v):
            p = next(j for j, x in enumerate(v) if x)
            pivots[p] = ([x/v[p] for x in v], [x/v[p] for x in w])
        else:
            basis.append(tuple(w))
    return basis


def rank(cols):
    return len(cols)-len(null(cols))


def wedge(i, j):
    return tuple(int((x, y) == (i, j))-int((x, y) == (j, i))
                 for x in range(8) for y in range(8))


def directions():
    v = [wedge(i, j+3) for i in range(3) for j in range(3) if i != j]
    v += [mix([1, -1], [wedge(i, i+3), wedge(2, 5)]) for i in range(2)]
    v += [wedge(i, 6) for i in (0, 1)] + [wedge(i, 7) for i in (3, 4)]
    check(rank(v) == 12, 'basis')
    return v


def act(Y, x):
    return mix(x, [Y[j::8] for j in range(8)])


def columns(B):
    return [y[j::8] for y in B for j in range(8)]


def spin(z):
    # All vectors in these two controls are real.
    return tuple(-x for x in z[3:6])+z[:3]+(-z[7], z[6])


def outer(X, Y):
    def term(x, y, i, j, k, l):
        return x[8*i+j]*y[8*k+l]-x[8*i+k]*y[8*j+l]+x[8*i+l]*y[8*j+k]
    return tuple(term(X, Y, *a)+term(Y, X, *a) for a in combinations(range(8), 4))


def evaluate(N, s, defective):
    if defective:
        a, b = (s, 1, 0), (1, -s, 0)
        c, d = (0, s, 1), (-s, 0, -1)
    else:
        a, b = (s, 1, 0), (-s, 7, 0)
        c, d = (1, s, 1), (4, -7*s, 140)
    return [act(Y, a+b+(0, 0))+act(Y, c+d+(0, 0)) for Y in N]


def reduce(N, defective=False):
    k = len(N)
    at_zero = evaluate(N, 0, defective)
    U = [tuple(-x for x in v) for v in at_zero]
    T = [mix([1, -1], cols) for cols in zip(evaluate(N, 1, defective), at_zero)]
    check(rank(T) == k, 'injectivity')
    W = [unit(i, k) for i in range(k)]
    while True:
        TW = [mix(w, T) for w in W]
        smaller = [z[:k] for z in null(U+TW)]
        if len(smaller) == len(W):
            break
        check(len(smaller) < len(W), 'sequence')
        W = smaller
    A = []
    for w in W:
        z, = null(TW+[mix(w, at_zero)])
        check(z[-1] == 1 and mix(z[:-1], TW) == mix(w, U), 'endomorphism')
        A.append(z[:-1])
    return [mix(w, N) for w in W], A


def simple():
    N = directions()
    W, A = reduce(N)
    check(len(W) == 8 and len(reduce(N[:8])[0]) == 4, 'surviving dimensions')
    for s in (-4, -3, -2, -1, 1, 2, 3, 4):
        mat = [mix([s, -1], [unit(i, len(A)), col]) for i, col in enumerate(A)]
        v, = null(mat)
        Y = mix(v, W)
        z, = null(evaluate(N, s, False))
        check(rank([Y, mix(z, N)]) == 1 and rank(columns([Y])) == 2, 'simple eigenspace')
        D = [mix(t, N) for t in null([outer(Y, X) for X in N])]
        check(len(D) == 4 and not any(outer(Y, Y)), 'linearized equations')
        support = columns(D)
        annihilator = null(list(zip(*support)))
        kB = len(null([sum((act(X, t) for t in annihilator), ()) for X in N]))
        dims = rank(support), kB
        check(dims == ((6, 8) if abs(s) >= 3 else (5, 5)), ('support', s))
        print('Simple root', s, '· tangent dimension', len(D), '· support and k(B)', dims)


def repeated():
    W, A = reduce(directions()[:8], True)
    check(len(W) == 4, 'defective primary dimension')
    power = A
    for j in range(1, 5):
        space = [mix(z, W) for z in null(power)]
        v = columns(space)
        d = rank(v + list(map(spin, v)))
        check(len(space) == j and d == (4 if j <= 2 else 6), ('primary filtration', j))
        print('Power', j, '· nullity', len(space), '· support after spin closure', d)
        power = [mix(c, A) for c in power]


def full_space():
    # Work one site at a time. Y times a Pauli letter has one nonzero output
    # in each column. Compute that output from the four local matrices.
    pauli = (((1, 0), (0, 1)), ((0, 1), (1, 0)), ((0, -1j), (1j, 0)), ((1, 0), (0, -1)))
    def local(A, b):
        rows = [a for a in range(2) if sum(pauli[2][a][r]*A[r][b] for r in range(2))]
        i, = rows
        return i
    move = [[local(A, b) for b in (0, 1)] for A in pauli]
    tests = [E for E in product(range(4), repeat=7) if sum(a != 0 for a in E) <= 2]
    check(len(tests) == 211, 'test list including identity')
    for word in range(128):
        hits = {sum(move[a][(word >> j) & 1] << j for j, a in enumerate(E)) for E in tests}
        expected = {w for w in range(128) if (w ^ word).bit_count() >= 5}
        check(hits == expected and len(hits) == 29, 'spin support')
    check(sum(comb(7, j) for j in range(1, 5)) == 98, 'common factor dimension')
    check(comb(128, 2)-190 == 7938 and comb(7936, 2)-comb(128, 4) == 20818080, 'full space')
    print('All 128 words times 211 operators · exactly 29 reachable words each')


def pair_witness():
    # Direct 128-component transitions on the three recovered, unnormalized columns.
    graph = (2, 49, 88, 100, 102, 90, 60)
    edges = [(i, j) for i, j in combinations(range(7), 2) if (graph[i] >> j) & 1]

    def g(h, x):
        q = sum(((x >> a) & (x >> b)) & 1 for a, b in edges)
        return (-1)**(q+(h & x).bit_count())

    cols = [[g(h, x) if h != 14 else g(14, x)+g(78, x) for x in range(128)]
            for h in (0, 14, 64)]
    def element(i, j, flip, sign):
        return sum(cols[i][x ^ flip]*cols[j][x]*(-1)**((x & sign).bit_count())
                   for x in range(128))

    norms = (128, 256, 128)
    check(all(element(i, j, 0, 0) == norms[i]*(i == j)
              for i, j in product(range(3), repeat=2)), 'orthogonal witness')
    failures, nonzero, tested = [], [], [0, 0, 0]
    for e in product('IXYZ', repeat=7):
        w = 7-e.count('I')
        if w not in (1, 2):
            continue
        tested[w] += 1
        a = int(''.join('1' if c in 'XY' else '0' for c in e), 2)
        b = int(''.join('1' if c in 'ZY' else '0' for c in e), 2)
        r = element(0, 0, a, b)
        if any(128*element(i, j, a, b) != r*norms[i]*(i == j)
               for i, j in product(range(3), repeat=2)):
            failures.append(''.join(e))
        elif r:
            nonzero.append((''.join(e), r, e.count('Y')))
    check(tested == [0, 21, 189] and failures == ['ZIIIIII'], 'Pauli tests')
    check(nonzero == [('IIIIIZX', 128, 0)], 'Pauli means')
    print('Recovered witness · all 189 pairs pass · only ZIIIIII fails')


if __name__ == '__main__':
    simple()
    repeated()
    full_space()
    pair_witness()
