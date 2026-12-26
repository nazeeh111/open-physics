"""Independent rational verification of the trace obstruction, without imports from moments.py.

Reconstruct the isometries column by column. Average the 625 trace words by
the 192 signed permutations with sign product +1. Solve for the mixture
by rational elimination.
Use Python 3.10 or later. No external libraries are required.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from pathlib import Path
import json

I = range(4)
S = tuple(tuple(1 - 2 * (i == j) for j in I) for i in I)
WORDS = list(product(range(5), repeat=4))


def verify(b):
    if not b:
        raise ValueError("inconsistent moment data")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def solve(M, b):
    rows = [[F(y) for y in r] + [F(x)] for r, x in zip(M, b, strict=True)]
    n = len(rows)
    for i in range(n):
        k = next((j for j in range(i, n) if rows[j][i]), None)
        verify(k is not None)
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
    ans = [r[-1] for r in rows]
    verify(all(dot(r, ans) == c for r, c in zip(M, b)))
    return ans


def images():
    dual = set()
    for pi in permutations(I):
        for a, b, c in product([-1, 1], repeat=3):
            w = (a, b, c, a*b*c)
            pairs = []
            for j in I:
                target = [S[i][j] * w[i] for i in I]
                hit = [(l, e) for l in I for e in [-1, 1]
                       if all(S[pi[i]][l] == e * target[i] for i in I)]
                verify(len(hit) == 1)
                pairs.append(hit[0])
            verify(len({l for l, e in pairs}) == 4)
            verify(sum(e == 1 for l, e in pairs) % 2 == 0)
            dual.add(tuple(pairs))
            yield tuple(5 if i == 4 else (pi[i]+1)*w[i] for i in range(5))
    verify(len(dual) == 192)


def words():
    # Use the same averaging group for the two data sets. Check every orbit.
    g = list(images())
    full = {}
    for raw in WORDS:
        counts = Counter()
        for p in g:
            t = tuple(p[i] for i in raw)
            counts[tuple(abs(x)-1 for x in t)] += (-1)**sum(x < 0 for x in t)
        key = tuple(sorted((w, m) for w, m in counts.items() if m))
        full.setdefault(key, []).append(raw)
    verify(sum(map(len, full.values())) == 625)
    return full


def iso(data, n):
    signs, rows = data
    verify(len(rows) == len(signs) == n and min(map(abs, signs)) > 0)
    cols = []
    for j in range(n):
        c = [signs[j] * (i == j) for i in I]
        for k in reversed(range(n)):
            v = [0]*k + rows[k]
            t = F(2 * dot(c, v), dot(v, v))
            c = [x - t*y for x, y in zip(c, v, strict=True)]
        cols.append(c)
    verify(all(dot(a, b) == int(i == j)
               for i, a in enumerate(cols) for j, b in enumerate(cols)))
    return cols


def determinant(M):
    if not M:
        return 1
    return sum((-1)**j * a * determinant([r[:j] + r[j+1:] for r in M[1:]])
               for j, a in enumerate(M[0]))


def traces(M, d, table):
    k = range(len(d))
    n = sum(x**4 for x in d)
    den = lcm(*(x.denominator for m in M for row in m for x in row))
    letter = [[[int(m[i][j]*den)*d[j] for j in k] for i in k] for m in M]
    letter.append([[int(i == j)*den*d[i] for j in k] for i in k])
    pair = {(i, j): [[sum(letter[i][a][t]*letter[j][t][b] for t in k)
                       for b in k] for a in k] for i, j in product(range(5), repeat=2)}
    val = {(i, j, l, h): sum(pair[i, j][a][b]*pair[l, h][b][a] for a, b in product(k, repeat=2))
           for i, j, l, h in WORDS}
    return [F(sum(m*val[w] for w, m in key), 192*den**4*n) for key in table]


def read(item, q, table):
    d, us, bs = item
    n = len(d)
    k = range(n)
    verify(n in [2, 3] and min(d) > 0 and len(us) == len(bs) == 4)
    for m in bs:
        verify(len(m) == n and all(len(row) == n for row in m))
        verify(all(m[i][j] == m[j][i] for i, j in product(k, repeat=2)))
        for sign in [-1, 1]:
            H = [[q*(i == j) + sign*m[i][j] for j in k] for i in k]
            for l in range(1, n+1):
                verify(determinant([r[:l] for r in H[:l]]) > 0)
    U = [iso(data, n) for data in us]
    A = [[[sum(S[i][p]*u[a][p]*u[b][p] for p in I)
           for b in k] for a in k] for i, u in enumerate(U)]
    B = [[[F(x, q) for x in row] for row in m] for m in bs]
    X = [x*x for x in d]
    norm = dot(X, X)
    kor = sum(S[i][j] * A[i][a][b] * B[j][b][a] * X[a] * X[b]
              for i, j, a, b in product(I, I, k, k)) / (8*norm)
    bonus = F(0)
    for j in I:
        v = [sum(u[a][j] for u in U)*F(X[a], 4) for a in k]
        bonus += (dot(v, v) + sum(v[i]*dot(row, v) for i, row in enumerate(B[j]))) / (2*norm)
    verify(0 <= bonus <= 1 and abs(kor) <= 1)
    h = [x-y for x, y in zip(traces(A, d, table), traces(B, d, table))]
    return kor, bonus, h


def check(path):
    q, data = json.loads(Path(path).read_text())
    verify(len(data) == 7 and q > 0)
    table = words()
    k, p, h = zip(*(read(t, q, table) for t in data))
    eq = [list(t) for t in zip(*h)]
    nonzero = []
    for z in eq:
        if any(z) and z not in nonzero:
            nonzero.append(z)
    verify(len(nonzero) == 6 and len(table[()]) == 536)
    counts = [sum(len(pre) for row, pre in zip(eq, table.values()) if row == z)
              for z in nonzero]
    verify(sorted(counts) == [4, 8, 12, 16, 24, 24])
    w = solve([[1]*7] + nonzero, [1]+[0]*6)
    verify(min(w) > 0 and sum(w) == 1)
    verify(all(dot(w, row) == 0 for row in eq))
    u = F(2078817, 400000)
    verify(u > 5 and u**3 - 2*u**2 - 17*u + 2 > 0)
    gap = dot(k, w) + 8*dot(p, w)/(u-1) - u/2
    verify(gap > F(95598, 10**9))
    print("All 625 ordered traces agree after averaging and mixing.")
    print("Weights times 10^12, rounded down", [int(x*10**12) for x in w])
    print("Excess lower bound times 10^12, rounded down", int(gap*10**12))


if __name__ == "__main__":
    check(Path(__file__).with_name("moments.json"))
