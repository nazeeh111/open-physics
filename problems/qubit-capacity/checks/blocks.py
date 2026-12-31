"""Exact threshold for symmetric and permutation-averaged blocks of size >= 3.

Python standard library only. The threshold is specified by a rational contraction
test. Candidate directions can be obtained by a semidefinite program, but the
proof uses only polynomial identities, rational bounds and linear systems.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def rref(rows, ncols):
    rows = [[F(x) for x in row] for row in rows]
    pivots = []
    for k in range(ncols):
        i = len(pivots)
        j = next((j for j in range(i, len(rows)) if rows[j][k]), None)
        if j is None:
            continue
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x / rows[i][k] for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[k]:
                rows[j] = [x-row[k]*y for x, y in zip(row, rows[i])]
        pivots.append(k)
    return pivots, rows


def solve(matrix, rhs):
    width = len(matrix[0])
    pivots, rows = rref([r+[x] for r, x in zip(matrix, rhs)], width)
    assert pivots == list(range(width))
    coeff = [r[-1] for r in rows[:width]]
    assert matvec(matrix, coeff) == rhs
    return coeff


def matvec(A, v):
    return [sum(x*y for x, y in zip(row, v)) for row in A]


def inverse(A):
    n = len(A)
    pivots, rows = rref([r+[int(i == j) for j in range(n)]
                         for i, r in enumerate(A)], n)
    assert pivots == list(range(n))
    return [r[n:] for r in rows]


def labels(n):
    return [(b, j) for b in range(n, -1, -2) for j in range(b+1)]


def add_mixed(probabilities):
    # Couple a maximally mixed qubit in the spin basis.
    out = defaultdict(F)
    for (b, j), x in probabilities.items():
        y = x/(2*(b+1))
        out[b+1, j] += y*(b-j+1)
        out[b+1, j+1] += y*(j+1)
        if j:
            out[b-1, j-1] += y*j
        if j < b:
            out[b-1, j] += y*(b-j)
    return out


def target(n, a, t):
    # Probability per output spin label, summed over its multiplicity.
    assert a in (n, n-2)
    p, r = (1+t)/2, (1-t)/2
    h = {}
    for b, j in labels(a):
        k = (a-b)//2
        mult = comb(a, k)-(comb(a, k-1) if k else 0)
        h[b, j] = mult*p**(a-k-j)*r**(k+j)
    if n == a:
        return list(h.values())
    two = add_mixed(add_mixed(h))
    return [t*t*h.get(i, 0)+(1-t*t)*two[i] for i in labels(n)]


def highest(dims, k, symmetry):
    a, b, c = dims
    assert (a+b+c-k) % 2 == 0
    w = (a+b+c-k)//2
    words = [u for u in product(*(range(d+1) for d in dims)) if sum(u) == w]
    rows = defaultdict(lambda: [0]*len(words))
    for j, word in enumerate(words):
        for site, digit in enumerate(word):
            if digit:
                dest = list(word)
                dest[site] -= 1
                rows[tuple(dest)][j] += dims[site]-digit+1
        if symmetry:
            assert b == c
            x, y, z = word
            rows[word][j] -= 1
            rows[word][words.index((x, z, y))] += symmetry
    pivots, reduced = rref(rows.values(), len(words))
    basis = []
    for j in range(len(words)):
        if j in pivots:
            continue
        vec = {words[j]: F(1)}
        for i, col in enumerate(pivots):
            if reduced[i][j]:
                vec[words[col]] = -reduced[i][j]
        basis.append(vec)
    return basis


def descend(dims, vec, step):
    out = defaultdict(F)
    for word, x in vec.items():
        for site, digit in enumerate(word):
            if digit < dims[site]:
                dest = list(word)
                dest[site] += 1
                out[tuple(dest)] += x*F(digit+1, step)
    return {word: x for word, x in out.items() if x}


def moments(n, dims, k, u, v):
    a, b, c = dims
    out = defaultdict(F)
    for l in range(k+1):
        for key, x in u.items():
            i, j, h = key
            if i == a and key in v:
                y = x*v[key]*F((a+1)*comb(b, j)*comb(c, h), 2*(k+1)*comb(k, l))
                out[b, j] += y
                out[c, h] += y
        u, v = descend(dims, u, l+1), descend(dims, v, l+1)
    assert not u and not v
    return [out[q] for q in labels(n)]


@lru_cache(None)
def block(n, a, b, c, k, sign):
    dims = (a, b, c)
    basis = highest(dims, k, sign)
    return [[moments(n, dims, k, u, v) for v in basis] for u in basis]


def quadratic(A, v):
    assert len(v) == len(A) and v
    return [sum(v[i]*v[j]*A[i][j][k] for i in range(len(v)) for j in range(len(v)))
            for k in range(len(A[0][0]))]


def pairing(A, w):
    return [[sum(x*y for x, y in zip(col, w)) for col in row] for row in A]


# Output spins b/2,c/2, total spin k/2, exchange parity, direction in RREF basis.
COLUMNS = {
    (3, 1): [(3, 3, 7, 1, (1,)), (1, 1, 1, 1, (1,)), (1, 1, 3, 1, (1,)),
             (3, 1, 3, 0, (-39, 128))],
    (4, 2): [(4, 2, 2, 0, (0, 1)), (4, 2, 4, 0, (0, 1, 0)),
             (2, 2, 2, 1, (0, 1)), (2, 0, 0, 0, (1,)), (0, 0, 2, 1, (1,)),
             (4, 2, 4, 0, (-1, 2, -11)), (2, 2, 2, 1, (-19, -32))],
    (4, 4): [(4, 4, 0, 1, (1,)), (4, 0, 0, 0, (1,)), (2, 2, 0, 1, (1,)),
             (4, 4, 4, 1, (6, 1, 11)), (4, 4, 4, 1, (3659, 4635, 125000)),
             (4, 2, 2, 0, (36015, -84206, 500000)),
             (4, 4, 4, 1, (439, 208, 4096)), (4, 2, 2, 0, (11, -24, 128)),
             (4, 2, 2, 0, (363, -763, 4096))],
    (5, 5): [(5, 5, 1, -1, (1,)), (3, 3, 1, 1, (1,)),
             (5, 5, 5, 1, (1, 3, 128)), (5, 5, 5, 1, (28, 89, 4096)),
             (5, 3, 3, 0, (24837, -43806, 138372, -1000000)),
             (5, 1, 1, 0, (-187137, 1000000)), (5, 1, 1, 0, (-355, 2048)),
             (5, 3, 3, 0, (132, -185, 546, -4096)),
             (5, 3, 3, 0, (29263, -44490, 134315, -1000000)),
             (5, 5, 5, 1, (44308, 42147, 1000000)),
             (5, 5, 5, -1, (579, 200555, 500000)), (5, 3, 5, 0, (7, -6, 415, -4096))]
}


def try_columns(n, a, cols):
    A = []
    for b, c, k, sign, v in cols:
        col = quadratic(block(n, a, b, c, k, sign), v)
        assert min(col) >= 0 and sum(col) > 0
        A.append([x/sum(col) for x in col])
    rhs = target(n, a, F(683, 1000))
    u = solve([list(row) for row in zip(*A)], rhs)
    assert min(u) > 0 and sum(u) == 1
    print("n =", n, "spin =", str(F(a, 2)), "verified", len(u), "positive weights at 683/1000")


ACTIVE = [(3, 3, 3, 1), (3, 3, 3, -1), (3, 1, 1, 0)]
INITIAL = list(map(F, (
    ".682113575515475", "-.368971223001557", "1.414817082283382",
    "-1.030912966761421", "4.919890341267819", ".095025430142662",
    ".970151336069115", ".083095345071042", ".233384721600609",
    "-.272853340529600", ".261251450134271", ".000054465775988",
    ".204653524718243")))
SIZE = 13


def equations(x):
    # Unknowns: t, six separating coefficients, three directions, three scales.
    t, w = x[0], x[1:7]
    out = [sum(w)-6] + [-u for u in target(3, 3, t)]
    for j, key in enumerate(ACTIVE):
        v = [x[7+j], F(1)]
        E = block(3, 3, *key)
        out[1:7] = [z+x[10+j]*y for z, y in zip(out[1:7], quadratic(E, v))]
        out += matvec(pairing(E, w), v)
    return out


def derivative(f, x, i):
    # Centered differences at two step sizes, exact on polynomials of degree <=3.
    def at(k):
        z = x.copy()
        z[i] += k
        return f(z)
    return [(a-8*b+8*c-d)/12 for a, b, c, d in zip(at(-2), at(-1), at(1), at(2))]


def jacobian(x):
    return [list(row) for row in zip(*(derivative(equations, x, i) for i in range(SIZE)))]


def norm(A):
    return max(sum(map(abs, row)) for row in A)


def certify():
    point = INITIAL[:]
    for _ in range(2):
        correction = matvec(inverse(jacobian(point)), equations(point))
        point = [F(round((x-y)*10**45), 10**45) for x, y in zip(point, correction)]
    radius = F(1, 10**28)
    inv = inverse(jacobian(point))
    assert max(map(abs, point))+radius < 6 and norm(inv) < 10**8
    assert max(map(abs, matvec(inv, equations(point)))) < radius/4
    assert max(abs(y) for key in ACTIVE for row in block(3, 3, *key)
               for v in row for y in v) <= 100
    # Each equation has coefficient l1 norm < 10^4 before collecting terms.
    # On the whole box |x|<=6 each second partial is <= 6*6*10^4.
    assert norm(inv)*SIZE**2*360000*radius < F(1, 4)
    assert min(point[10:]) > radius
    low, high = point[0]-radius, point[0]+radius
    assert F(".682113575515474") < low < high < F(".682113575515476")
    assert F(".238414818363393") < 3*(1-high)/4 < 3*(1-low)/4 < F(".238414818363395")
    t, w = point[0], point[1:7]
    dt = derivative(lambda x: target(3, 3, x[0]), [t], 0)
    assert sum(x*y for x, y in zip(w, dt)) < -1 and 1000*radius < F(1, 10)
    count = 0
    for b in (3, 1):
        for c in range(b, 0, -2):
            dimension = 0
            for k in range(1, b+c+4, 2):
                for sign in ((1, -1) if b == c else (0,)):
                    E = block(3, 3, b, c, k, sign)
                    d = len(E)
                    dimension += (k+1)*d
                    if d == 0:
                        continue
                    assert d <= 2
                    count += 1
                    A = pairing(E, w)
                    delta = radius*max(sum(map(abs, v)) for row in E for v in row)
                    assert A[0][0]-delta > 0
                    if (b, c, k, sign) in ACTIVE:
                        assert d == 2
                        # The last six exact polynomial equations force the kernel.
                    elif d == 2:
                        assert A[0][1] == A[1][0]
                        assert (A[0][0]-delta)*(A[1][1]-delta) > (abs(A[0][1])+delta)**2
            assert dimension == 4*(b+1)*(c+1)
    assert count == 17
    unit = 10**24
    assert int(unit*low) == int(unit*high) == 682113575515474996977718
    print("Isolating t in", int(unit*low), int(unit*high)+1, "divided by 10^24")
    print("Strict sign of normal derivative and positivity for all", count, "blocks verified")


if __name__ == "__main__":
    certify()
    for (n, a), cols in COLUMNS.items():
        try_columns(n, a, cols)
