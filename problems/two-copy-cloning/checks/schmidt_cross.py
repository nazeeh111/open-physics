"""Second arithmetic check. No dependency on the project verifier.

Construct the invariant entries by generator closure and project the
raw integer coefficients orthogonally off the normalization equations.
"""
from collections import Counter
from fractions import Fraction as F
import gzip
from itertools import product
import json
from math import gcd, lcm
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

here = Path(__file__).resolve().parent
I = range(4)
labels = list(product(I, (1, -1)))
rows = list(product((0, 1), labels, I, I))
size = len(rows)
pos = {r: i for i, r in enumerate(rows)}


def chi(i, j):
    return (-1) ** ((i >> 1) * (j & 1) + (i & 1) * (j >> 1))


def generators(p, a, i, j):
    k, t = a
    yield 1-p, a, i, j
    yield p, (k, -t), i, j
    if p:
        yield p, (k ^ 1, t), i, j
    else:
        yield p, (k, t*chi(1, k)), i ^ 1, j ^ 1
    for g in ((0,2,1,3), (0,1,3,2)):
        yield p, (g[k], t), g[i], g[j]
    yield p, a, j, i


permutations = list(zip(*([pos[x] for x in generators(*r)] for r in rows)))
J = permutations[-1]


def close(include_transpose, start):
    ops = permutations if include_transpose else permutations[:-1]
    bins = [[None]*size for _ in rows]
    for i in range(size):
        for j in range(i, size):
            if bins[i][j] is not None:
                continue
            bins[i][j] = bins[j][i] = start
            todo = [(i, j)]
            while todo:
                x,y = todo.pop()
                for op in ops:
                    u,v = op[x], op[y]
                    if bins[u][v] is None:
                        bins[u][v] = bins[v][u] = start
                        todo.append((u,v))
                    else:
                        assert bins[u][v] == start
            start += 1
    return bins, start


G, num_G = close(True, 0)
H, num_GH = close(False, num_G)
assert (num_G,num_GH) == (90,218)


def diag(p,i):
    return [pos[p,a,i,i] for a in labels]


def orthogonal_basis(lift):
    n = num_GH if lift else num_G
    # Equations <R_y, X>=<T_y,X>, with X on Bob setting 3 as reference.
    equations = set()
    for y in range(size):
        u = Counter(G[x][y] for x in diag(1,3))
        for M in ([G,H] if lift else [G]):
            for p,i in product((0,1), I):
                v = Counter(M[x][y] for x in diag(p,i))
                v.subtract(u)
                eq = tuple(sorted((j,x) for j,x in v.items() if x))
                if eq:
                    equations.add(eq)
    basis = []
    for eq in sorted(equations):
        w = [0]*n
        for j,x in eq:
            w[j] = x
        for v, norm2 in basis:
            d = sum(a*b for a,b in zip(v,w))
            if d:
                w = [b*norm2 - a*d for a,b in zip(v,w)]
                g = gcd(*w)
                if g == 0:
                    break
                w = [x//g for x in w]
        if any(w):
            assert all(sum(x*y for x,y in zip(v,w)) == 0 for v,_ in basis)
            basis.append((w, sum(x*x for x in w)))
    assert len(basis) == (17 if lift else 7)
    return basis


def gram(factors, n):
    # Stream the lower triangle, doubling off-diagonals.
    assert all(len(row)==n and all(type(x)==int for x in row) for row in factors)
    cols = list(zip(*factors))
    for i,u in enumerate(cols):
        for j in range(i+1):
            t = sum(x*y for x,y in zip(u,cols[j]))
            if t:
                yield i,j,t*(1 if i==j else 2)


def check(name, s, k, beta, tol, lift):
    with gzip.open(here / (name+".json.gz")) as f:
        data = json.load(f)
    assert (F(*data.pop("s")), F(*data.pop("k")), F(data.pop("u"),10**8)) == (s,k,beta)
    scale = data.pop("scale")
    assert scale == 10**(14 if lift else 12)
    rate = k + 1/k
    # Use one common denominator for objective and Gram weights.
    gamma8, delta16 = 1/(2*(s-1)), 1/(2*(s*s-1))
    den = lcm(rate.denominator*scale**2, 4, beta.denominator,
              gamma8.denominator, delta16.denominator)
    gamma8, delta16 = int(gamma8*den), int(delta16*den)
    c = [0]*(num_GH if lift else num_G)
    for x,y in product(diag(1,3),repeat=2):
        c[G[x][y]] -= int(beta*den)
    for a,b in product(labels, repeat=2):
        k0,t = a
        l,h = b
        def entry(i,j,u,v):
            return G[pos[0,a,i,u]][pos[1,b,j,v]]
        for i,j in product(I,repeat=2):
            c[entry(i,j,i,j)] += t*h*chi(i,k0)*chi(j,l)*chi(i,j)*(den//4)
        if t*h*chi(k0,l)==1:
            col = Counter((i,k0) for i in I)
            row = Counter((l,j) for j in I)
            diff = col.copy()
            diff.subtract(row)
            for vec,w in [(col,gamma8),(row,gamma8),(diff,-delta16)]:
                for (i,j), (u,v) in product(vec, repeat=2):
                    c[entry(i,j,u,v)] += w*vec[i,j]*vec[u,v]
    # Gram factors for the global and the five reshuffled tests.
    q = den//(scale*scale)
    for i,j,t in gram(data.pop("g"),size):
        c[G[i][j]] += q*t
    for key in list(data):
        if key[0] != 'p':
            continue
        p,a,t,r,b,h = map(int, key[1:].split(','))
        for x,y,d in gram(data.pop(key),16):
            i,j = divmod(x,4)
            u,v = divmod(y,4)
            c[G[pos[p,(a,t),i,u]][pos[r,(b,h),j,v]]] += q*d
    if lift:
        for key, sign in [('l',-1),('r',1)]:
            for i,j,d in gram(data.pop(key),size):
                c[H[i][j]] += q*d
                c[G[J[i]][j]] += sign*q*d
        for i,j,d in gram(data.pop("a"),size):
            c[G[i][j]] += int(q*rate)*d
            c[H[i][j]] -= q*d
            c[H[J[i]][J[j]]] -= q*d
    slice_rows = [((a,t),i) for t,a,i in product((1,-1),I,I)]
    other_rows = list(product(labels,I))
    negative = c.copy()
    M = H if lift else G
    assert lift or k == 1
    block = list(gram(data.pop("slice"),32))
    for x,y,d in block:
        a,i = slice_rows[x]
        b,j = slice_rows[y]
        c[M[pos[0,a,0,i]][pos[0,b,0,j]]] -= q*d
        if a == b:
            for z in diag(1,3):
                c[G[z][pos[0,a,i,j]]] += q*d
    # Negative control. Reading slice rows in full Gram label order
    # must destroy the certificate.
    for x,y,d in block:
        a,i = other_rows[x]
        b,j = other_rows[y]
        negative[M[pos[0,a,0,i]][pos[0,b,0,j]]] -= q*d
        if a == b:
            for z in diag(1,3):
                negative[G[z][pos[0,a,i,j]]] += q*d
    assert not data
    basis = orthogonal_basis(lift)
    bad = negative.copy()
    for v, norm2 in basis:
        factor = F(sum(x*y for x,y in zip(v,negative)), norm2)
        bad = [x-factor*y for x,y in zip(bad,v)]
    assert beta + sum(map(abs,bad))/den > s
    residual = c.copy()
    for v, norm2 in basis:
        factor = F(sum(x*y for x,y in zip(v,c)), norm2)
        residual = [x-factor*y for x,y in zip(residual,v)]
    assert all(sum(x*y for x,y in zip(v,residual)) == 0 for v,_ in basis)
    err = sum(map(abs,residual))/den
    print(name, 'variables', len(c), 'rank', len(basis), 'projected error', err,
          'wrong label order rejected', flush=True)
    assert 5<s and s**3-2*s*s-17*s+2 < 0
    assert beta + err < s
    assert err < tol


check("equal",F(2597,500),F(1),F("5.19282462"),F(".0008"),False)
check("spread",F(3248,625),F(28,25),F("5.19662853"),F(".00000001"),True)
