#!/usr/bin/env python3
"""Exact finite tests for compact-transfer.tex. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product


def zeros(n):
    return [[F() for _ in range(n)] for _ in range(n)]


def graph(side, dimension):
    vertices = list(product(range(side), repeat=dimension))
    edges = []
    for a, x in enumerate(vertices):
        for j in range(dimension):
            y = list(x)
            y[j] = (x[j] + 1) % side
            edges.append((a, vertices.index(tuple(y))))
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges)
    return list(range(len(vertices))), edges


def det(matrix):
    # Only positive-definite matrices are used, so no pivoting is needed.
    a = [list(row) for row in matrix]
    answer = F(1)
    for j, row in enumerate(a):
        assert row[j] > 0
        answer *= row[j]
        for i in range(j + 1, len(a)):
            scale = a[i][j] / row[j]
            for k in range(j + 1, len(a)):
                a[i][k] -= scale * row[k]
    return answer


def hessian(a, edges, mass2, full_degree):
    idx = {i: j for j, i in enumerate(a)}
    m = zeros(len(a))
    degree = [0] * len(a)
    for u, v in edges:
        i, j = idx[u], idx[v]
        m[i][j] -= 1
        m[j][i] -= 1
        degree[i] += 1
        degree[j] += 1
    for i, d in enumerate(degree):
        m[i][i] += d + mass2 * F(d, full_degree)
    return m


def oscillator():
    count = 0
    for n, q in product(range(3, 12), [F(1, 3), F(3, 5), F(11, 12)]):
        a, edges = graph(n, 1)
        h = hessian(a, edges, q + 1/q - 2, 2)
        assert det(h) == q**(-n) * (1 - q**n)**2
        cov = [(q**j + q**(n-j)) / ((1/q - q) * (1 - q**n)) for j in a]
        assert [sum(x*y for x, y in zip(row, cov)) for row in h] == [1] + [0]*(n-1)
        f = [((j+1) % n)**3 - j**3 for j in a]
        # A discrete derivative kills the spatial zero mode even with a
        # divergent common covariance offset.
        assert sum(f) == 0
        energy = sum(f[i]*cov[(i-j) % n]*f[j] for i in a for j in a)
        assert energy == sum(f[i]*(cov[(i-j) % n]+q**(-4*n))*f[j]
                             for i in a for j in a)
        count += 1
    print("cyclic determinant, image covariance and zero mode:", count)


def compression():
    count = 0
    for side, dimension in [(8, 1), (3, 2)]:
        a, edges = graph(side, dimension)
        n = len(a)
        for mass2 in (F(1, 100), F(4, 9)):
            h = hessian(a, edges, mass2, 2*dimension)
            whole = det(h)
            for size in range(n+1):
                for b in combinations(a, size):
                    part = det([[h[i][j] for j in b] for i in b])
                    assert part**n >= whole**size
                    count += 1
    print("principal determinant Jensen inequalities:", count)


def deletion():
    count = 0
    mass2 = F(1, 9)
    for side, dimension, depth in [(7, 1, 7), (3, 2, 2)]:
        a, edges = graph(side, dimension)
        h = hessian(a, edges, mass2, 2*dimension)
        floor = mass2 / (2*dimension * (mass2+4*dimension))
        deletes = [sub for r in range(depth+1) for sub in combinations(edges, r)]
        if dimension == 2:
            deletes.extend((tuple(e for e in edges if i in e) for i in a))
            deletes.append(tuple(edges))
        for sub in deletes:
            surviving = [e for e in edges if e not in sub]
            comps = [{j} for j in a]
            for i, j in surviving:
                u = next(s for s in comps if i in s)
                v = next(s for s in comps if j in s)
                if u != v:
                    comps.remove(v)
                    u.update(v)
            assert len(comps) <= len(sub)+1
            blocks = [s for s in comps if len(s) >= 2]
            for subset in product((0, 1), repeat=len(blocks)):
                b = sorted(set().union(*(s for s, use in zip(blocks, subset) if use)))
                inside = [(i, j) for i, j in surviving if i in b]
                assert all(j in b for i, j in inside)
                compressed = [[h[i][j] for j in b] for i in b]
                reduced = hessian(b, inside, mass2, 2*dimension)
                changed = [i for i in range(len(b)) if compressed[i] != reduced[i]]
                assert len(changed) <= 2*len(sub)
                assert det(reduced) >= det(compressed)*floor**len(changed)
                count += 1
    print("deleted bond components and relative determinants:", count)


def powers():
    count = 0
    for m in map(F, ["1/3", "1/8", "1/127"]):
        e = m**24
        assert e*m**(-4) == m**20
        assert m**12*m**(-5) == m**7
        for n in range(3, 15):
            u = m/n
            assert (7*n**3)*u**7 <= 7*F(1, n**4)
            assert n**4*u**20 <= F(1, n**16)
            count += 1
    print("norm and partition-function powers:", count)


if __name__ == "__main__":
    oscillator()
    compression()
    deletion()
    powers()
