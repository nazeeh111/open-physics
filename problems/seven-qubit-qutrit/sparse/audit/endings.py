"""Check the exceptional terminal systems and supply the independent tensor program."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, lcm
from subprocess import run

from linear import plus, neg, inside, lattice, rowbasis, tidy, parity, Ring
from tori import require


def serialize(A, M, Z, D):
    d = sorted(D)
    rows = [[len(d), len(M), len(A.zero), len(A.L)]]
    for t in A.L:
        j = next(i for i, v in enumerate(t) if v)
        rows.append([j, *t])
    for j, (u, b) in A.X.items():
        rows.append([j, b, *A.conjugate(u)])
    def multiple(L):
        return lcm(*(c.denominator for row in L for c in row.values()))
    def add(row, v):
        rows.append([len(row)])
        for (i, u), c in row.items():
            require((c*v).denominator == 1, 'clear denominators')
            rows.append([d.index(i), int(c*v), *u])
    for row in M:
        a = multiple([row])
        b = gcd(*(int(a*c) for c in row.values()))
        add(row, Fraction(a, b))
    common = multiple(Z)
    for row in Z:
        add(row, common)
    return ('\n'.join(' '.join(map(str, r)) for r in rows)+'\n').encode('ascii')


def signs(A, covered):
    for K in covered:
        for row in K:
            y = row[:-1]
            if inside(A.L, [(plus(y, y)+(0,),)]):
                yes = lattice(A.L+(y+(0,),))
                no = lattice(A.L+(y+(1,),))
                if inside(yes, covered) and inside(no, covered):
                    return True
    return False


def proportional(P):
    u = min(P)
    return {k: Fraction(x, P[u]) for k, x in P.items()}


def centered(P):
    y = tuple(map(min, zip(*P)))
    return proportional({plus(w, neg(y)): v for w, v in P.items()})


def ordinary_minor(U, V):
    T = Counter()
    for (s, a), x in U.items():
        for (r, b), y in V.items():
            if s != r:
                T[plus(a, b)] += x*y*(1 if s < r else -1)
    return tidy(T)


def sector_cases(A, M, Z, D, avoid):
    require(A.p == len(A.zero) == 4, 'four angles')
    require(inside(A.L, [((1, 1, 0, -1, 1),)]), 'ab=-d')
    for e in [0, 1]:
        require(inside(lattice(A.L+((0, 0, 1, -1, e),)), avoid), 'excluded ratio')
    require(all(parity(i & 76) == 1 for i in A.X), 'sign on the line')
    # Split just the even part of the marked triple, using a fourth
    # parity sign. At least one free row there must be nonzero.
    bins = [{j for j in D if parity(j & 76) == 1 and parity(j & 23) == b}
            for b in (1, -1)]
    require(all(k in bins[0] | bins[1] for i, row in enumerate(Z) if parity(i & 76) == 1
                for k, v in row), 'even slice')
    for U, s in zip(bins, (-1, 1)):
        require(len(U) == 2, 'sector cardinality')
        rows = [r for r in M if all(k in U for k, v in r)]
        g = {}
        for j in range(3):
            g[j, 1, 1] = comb(2, j)*s**j
            g[3, j, -j] = -comb(2, j)*s**j
        found = False
        for a, b in combinations(rows, 2):
            w = ordinary_minor(a, b)
            if not w or any(e[0] for e in w):
                continue
            t = {e[1:]: x for e, x in w.items()}
            if centered(t) == centered(g):
                found = True
                break
        require(found, 'sector relation')
    # Use d as the parameter, with b = +/-d.
    for s in (1, -1):
        for h in (0, 2):
            def remap(u, c):
                a, b, r, d = u
                return (b+h*r+d,), c * (-s)**(a % 2) * s**((b+r) % 2)
            X = {i: remap(u, x) for i, (u, x) in A.X.items()}
            def transfer(row):
                P = Counter()
                for (i, u), c in row.items():
                    t, a = remap(u, c)
                    P[i, t] += a
                return tidy(P)
            yield Ring((1, 0, X), ()), rowbasis(list(map(transfer, M))), list(map(transfer, Z)), D


def exceptional(A, M, Z, D):
    require(len(D) == 5 and A.p == len(A.zero) == 4, 'two phase family')
    require(inside(A.L, [((1, -1, 1, 0, 0), (0, -2, 1, 1, 1))]), 'phase elimination')
    d = sorted(D)
    def transfer(r):
        v = Counter()
        for (i, (a, b, c, e)), t in r.items():
            v[d.index(i), (a+b+2*e, c-a-e)] += t*(-1 if e % 2 else 1)
        return tidy(v)
    L = list(map(transfer, M))
    B = [row for row in L if all(i in {0, 2} for i, _ in row)]
    test = []
    for u, v in combinations(B, 2):
        m = ordinary_minor(u, v)
        if m:
            test.append(centered(m))
            test.append(centered({neg(i): c for i, c in m.items()}))
    require(any(len(r) == 1 for r in rowbasis(test)), 'constant in ideal')
    # A nonzero equation for 3 and 4 at every parameter.
    g = {(3, (-1, 1)): 1, (3, (0, 0)): 1, (4, (-1, 1)): -1, (4, (0, 0)): 1}
    require(any(r and proportional(r) == proportional(g) for r in L), 'last two columns')
    f = {}
    for j in range(5):
        f[j, 4-j] = -comb(4, j)
        f[j, 5-j] = (-1)**j*comb(4, j)
    require(any(row and all(i == 1 for i, w in row) and
                centered({w: x for (i, w), x in row.items()}) == centered(f)
                for row in L), 'modulus equation')
    for s in (1, -1):
        bins = Counter()
        for i, row in enumerate(Z):
            entry = Counter()
            for (j, (a, b, c, e)), t in row.items():
                if j == d[1]:
                    entry[(s*(a+b)) % 4] += t
            bins[parity(i & 3)] += (entry[0]-entry[2])**2+(entry[1]-entry[3])**2
        require(bins[1] == 2*bins[-1] > 0, 'unequal measurement probabilities')


class Last:
    def __init__(self, path):
        self.path = path
        self.results = Counter()

    def tensor(self, A, M, Z, D):
        data = serialize(A, M, Z, D)
        result = run([self.path], input=data, capture_output=True, check=True)
        rows, terms, removed, v, n, p = map(int, result.stdout.split())
        require(n == comb(len(D), 2) and (v == n or (n == 6 and v == 4 and p == 1)),
                'determinant elimination')
        self.results['Plucker' if p else 'linear'] += 1

    def __call__(self, j, k, n, A, M, Z, D, covered):
        if j == 7:
            require(A.five_term(), 'transition')
            self.results['transition'] += 1
        elif j == 11 and signs(A, covered):
            self.results['signs'] += 1
        elif (j, k, n) == (23, 0, 6):
            for case in sector_cases(A, M, Z, D, covered):
                self.tensor(*case)
            self.results['sectors'] += 1
        elif (j, k, n) == (26, 0, 0):
            exceptional(A, M, Z, D)
            self.results['five rows'] += 1
        else:
            self.tensor(A, M, Z, D)
