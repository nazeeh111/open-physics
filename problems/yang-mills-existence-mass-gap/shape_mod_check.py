#!/usr/bin/env python3
"""Shape-rigidity independent finite test. Modular graph Fourier elimination."""
from itertools import combinations, permutations, product
from math import gcd

edges = list(combinations(range(4), 2))
axes = tuple(permutations(range(4)))


def canon(word):
    selected = {e for i, e in enumerate(edges) if word >> i & 1}
    return min(sum(1 << edges.index(tuple(sorted((p[a], p[b]))))
                   for a, b in selected) for p in axes)


orbit = [canon(i) for i in range(64)]
classes = sorted(set(orbit))
assert len(classes) == 11 and classes[0] == 0


def congruences(use_k):
    # 0 as time. First three bits for temporal twists, others spatial.
    rows = []
    for b, e in product(range(8), repeat=2):
        row = [0]*len(classes)
        for v in range(8):
            x = classes.index(orbit[8*b+v])
            row[x] += (-1)**((e & v).bit_count())
        k = b.bit_count()
        bitorder = 3 + (k if k in use_k else 0)
        rows.append([(z << (6-bitorder)) % 64 for z in row])
    return rows


def guaranteed(rows):
    """First coordinate of all x such that rows . x = 0 mod 64."""
    m, n = len(rows), len(rows[0])
    A = [a[:] for a in rows]
    X = [[int(i == j) for j in range(n)] for i in range(n)]
    for pos in range(n):
        pivot, r, c = min((gcd(A[i][j], 64), i, j)
                          for i in range(pos, m) for j in range(pos, n))
        if pivot == 64:
            break
        A[r], A[pos] = A[pos], A[r]
        for a in A+X:
            a[pos], a[c] = a[c], a[pos]
        inv = pow(A[pos][pos] // pivot, -1, 64)
        A[pos] = [(i * inv) % 64 for i in A[pos]]
        assert A[pos][pos] == pivot
        for i in range(pos+1, m):
            q, rem = divmod(A[i][pos], pivot)
            assert not rem
            A[i] = [(x - q*y) % 64 for x, y in zip(A[i], A[pos])]
        for j in range(pos+1, n):
            q, rem = divmod(A[pos][j], pivot)
            assert not rem
            for a in A+X:
                a[j] = (a[j] - q*a[pos]) % 64
    assert all(i == j or x == 0 for i,row in enumerate(A)
               for j, x in enumerate(row))
    gens = []
    for i in range(n):
        q = 64 // gcd(64, A[i][i])
        y = [x[i]*q % 64 for x in X]
        assert not any(sum(z*f for z,f in zip(a,y)) % 64 for a in rows)
        gens.append(y)
    return gcd(64, *(y[0] for y in gens))


for mask in range(8):
    use = tuple(k for k in range(1,4) if mask >> (k-1) & 1)
    print(use, guaranteed(congruences(use)))
assert guaranteed(congruences([1,2,3])) == 8
print('all 64 graphs, 11 isomorphism types, 64 Fourier congruences pass')
