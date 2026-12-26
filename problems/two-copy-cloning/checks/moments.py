"""Exact counterexample for separate trace corrections.

Use Python 3.10 or later. All decisions use only integer arithmetic.
The data give the seven inputs compressed in the proof of the trace
obstruction. Each record is [diagonal, isometries, contraction numerators].
Each isometry is [column signs, reflection vectors].
"""
from itertools import permutations, product
from pathlib import Path
from math import prod, lcm
import json

J = range(4)
S = [[1 - 2 * (i == j) for j in J] for i in J]


def require(test):
    if not test:
        raise ArithmeticError("failed certificate condition")


def transpose(a):
    return [list(r) for r in zip(*a, strict=True)]


def scale(x, a):
    return [[x * y for y in row] for row in a]


def total(*ms):
    return [[sum(c) for c in zip(*rows, strict=True)] for rows in zip(*ms, strict=True)]


def identity(n, x=1):
    return [[x * (i == j) for j in range(n)] for i in range(n)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def mult(a, b):
    cols = transpose(b)
    return [[dot(u, v) for v in cols] for u in a]


def trprod(a, b):
    return sum(dot(u, v) for u, v in zip(a, transpose(b), strict=True))


def columns(a, xs):
    return [[x * y for x, y in zip(row, xs, strict=True)] for row in a]


def group():
    dual = set()
    for pi, z in product(permutations(J), product((-1, 1), repeat=4)):
        if prod(z) != 1:
            continue
        p = [[z[i] * (pi[i] == j) for j in J] for i in J]
        q4 = mult(mult(S, p), S)
        q = [[x // 4 for x in r] for r in q4]
        require(scale(4, q) == q4 and mult(q, transpose(q)) == identity(4))
        require(prod(map(sum, q)) == 1)
        dual.add(tuple(map(tuple, q)))
    require(len(dual) == 192)


def isometry(pair, n):
    signs, data = pair
    require(len(signs) == len(data) == n and all(abs(x) == 1 for x in signs))
    v = identity(4)
    c = 1
    for j, row in enumerate(data):
        u = [0] * j + row
        e = dot(u, u)
        require(len(u) == 4 and e > 0)
        a = total(identity(4, e), [[-2 * x * y for x in u] for y in u])
        v = mult(v, a)
        c *= e
    u = columns([r[:n] for r in v], signs)
    require(mult(transpose(u), u) == identity(n, c * c))
    return u, c


def positive(m):
    require(m == transpose(m))
    while m:
        require(m[0][0] > 0)
        m = [[m[0][0] * x - row[0] * y for x, y in zip(row[1:], m[0][1:])]
             for row in m[1:]]


def words(a, d):
    # Index 4 denotes D. Assign a common scale to all five letters.
    v = [columns(t, d) for t in a] + [columns(identity(len(d)), d)]
    w = [[mult(x, y) for y in v] for x in v]

    def f(i, j, k, l):
        return trprod(w[i][j], w[k][l])

    return [sum(f(i, i, 4, 4) for i in J), sum(f(i, 4, i, 4) for i in J),
            sum(f(i, i, i, i) for i in J),
            sum(f(i, i, j, j) for i, j in permutations(J, 2)),
            sum(f(i, j, i, j) for i, j in permutations(J, 2)),
            sum(f(*t) for t in permutations(J))]


def entry(item, q):
    d, us, b = item
    n = len(d)
    require(2 <= n <= 3 and min(d) > 0 and len(us) == len(b) == 4)
    for v in b:
        require(len(v) == n and all(len(row) == n for row in v))
        for sign in (-1, 1):
            positive(total(identity(n, q), scale(sign, v)))
    x = [r * r for r in d]
    norm = dot(x, x)
    dec = [isometry(e, n) for e in us]
    c = lcm(*(z for _, z in dec))
    u = [scale(c // z, v) for v, z in dec]
    a = [mult(columns(transpose(v), row), v) for v, row in zip(u, S)]
    k0 = total(*u)
    # kappa and the bonus have common denominator 32 c^2 q norm.
    k = 4 * sum(S[i][j] * trprod(columns(a[i], x), columns(b[j], x))
                for i, j in product(J, repeat=2))
    p = 0
    for r, v in zip(columns(k0, x), b):
        p += q * dot(r, r) + dot(r, [dot(e, r) for e in v])
    den = 32 * c**2 * q * norm
    require(0 <= p <= den)
    # Lift both word arrays to the common denominator (c^2 q)^4 norm.
    a1 = words([scale(q, t) for t in a], d)
    b1 = words([scale(c*c, t) for t in b], d)
    m = [l - r for l, r in zip(a1, b1)]
    # Two active letters instead of four in the first two sums.
    m[:2] = [z * (c*c*q)**2 for z in m[:2]]
    factor = (c*c*q)**3
    return [den * factor, *(32 * z for z in m), k * factor, p * factor]


def determinant(a):
    # Fraction-free elimination. The given examples have nonzero pivots.
    m = [row[:] for row in a]
    den = 1
    for _ in range(len(a) - 1):
        num = m[0][0]
        require(num != 0)
        r = [[num * x - row[0]*y for x, y in zip(row[1:], m[0][1:])]
             for row in m[1:]]
        require(all(x % den == 0 for row in r for x in row))
        m = [[x // den for x in row] for row in r]
        den = num
    return m[0][0]


def test(path):
    q, data = json.loads(Path(path).read_text())
    require(len(data) == 7 and q > 0)
    require(sum(len(z[0]) for z in data) == 19)
    rows = transpose([entry(t, q) for t in data])
    m = rows[1:7]
    w = [(-1)**i * determinant([r[:i] + r[i+1:] for r in m]) for i in range(7)]
    if w[0] < 0:
        w = [-x for x in w]
    require(min(w) > 0 and all(dot(w, z) == 0 for z in m))
    t0, k, p = [dot(w, rows[i]) for i in (0, 7, 8)]
    a, c = 51970425, 10**7
    require(a > 5*c and a**3 - 2*c*a*a - 17*c*c*a + 2*c**3 > 0)
    num = (2*c*k-a*t0)*(a-c) + 16*c*c*p
    den = 2*c*t0*(a-c)
    require(10**9*num > 95598*den > 0)
    print("Symmetrized input dimension", 192 * sum(len(z[0]) for z in data))
    print("Weights times 10^12, rounded down", [x*y*10**12//t0 for x, y in zip(w, rows[0])])
    print("Excess lower bound times 10^12, rounded down", num*10**12//den)
    print("All six cancellations are exact.")


if __name__ == "__main__":
    group()
    test(Path(__file__).with_name("moments.json"))
