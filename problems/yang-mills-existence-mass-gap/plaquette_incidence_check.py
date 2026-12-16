"""Exact incidence and triangle checks in a finite noncommutative group.

The dihedral group tests multiplication order and central ambiguities only.
It does not test the analytic genericity or Sard arguments.
"""
from itertools import combinations, product
from random import Random

G = tuple(range(8))
indices = tuple(range(4))
pairs = tuple(combinations(indices, 2))
triples = tuple(combinations(indices, 3))


def mul(a, b):
    return (((a >> 2) ^ (b >> 2)) << 2) | ((a+(-b if a >= 4 else b)) & 3)


def word(*x):
    out = 0
    for y in x:
        out = mul(out, y)
    return out


inv = {x: next(y for y in G if mul(x, y) == 0) for x in G}
center = {x for x in G if all(mul(x, y) == mul(y, x) for y in G)}


def conj(x, y):
    return word(x, y, inv[x])


def triangle_check():
    count = accepted = 0
    for a, b, c in product(G, repeat=3):
        test = all(word(conj(r, a), conj(s, b), conj(t, c)) == 0
                   for r, s, t in product(G, repeat=3))
        goal = {a, b, c} <= center and word(a, b, c) == 0
        assert test == goal
        accepted += test
        count += 1
    for data in product(center, repeat=6):
        angles = dict(zip(pairs, data))
        for i, j in pairs:
            angles[j, i] = inv[angles[i, j]]
        test = all(word(angles[i, j], angles[j, k], angles[k, i]) == 0
                   for i, j, k in triples)
        c = [0, angles[1, 0], angles[2, 0], angles[3, 0]]
        assert test == all(angles[i, j] == word(c[i], inv[c[j]]) for i, j in pairs)
    return count, accepted


def patch_checks():
    rng = Random(590)
    count = wrong = 0
    def draw():
        return rng.choice(G)
    def key(i, j, k):
        return (min(i, j), max(i, j), k)

    for _ in range(256):
        u = [draw() for _ in indices]
        g = {(i, j): draw() for i, j in product(indices, repeat=2)}
        h = {(i, j, k): draw() for i, j, k in product(indices, repeat=3) if i <= j}
        f = {(i, j): word(u[i], g[i, j], inv[g[j, i]], inv[u[j]]) for i, j in pairs}
        ff = {(i, j, k): word(g[i, j], h[key(i, j, k)], inv[h[key(i, k, j)]],
                              inv[g[i, k]]) for i in indices for j, k in pairs}
        assert (len(u)+len(g)+len(h), len(f)+len(ff)) == (60, 30)
        gg = {(i, i): g[i, i] for i in indices}
        for i, j in pairs:
            gg[j, i] = g[j, i]
            gg[i, j] = word(inv[u[i]], f[i, j], u[j], gg[j, i])
        assert gg == g
        hh = {(i, i, i): h[i, i, i] for i in indices}
        def ratio(i, j, k):
            z = ff[i, j, k] if j < k else inv[ff[i, k, j]]
            return word(inv[g[i, j]], z, g[i, k])
        for i in indices:
            for k in indices:
                if i != k:
                    hh[key(i, k, i)] = h[key(i, k, i)]
                    hh[i, i, k] = word(ratio(i, i, k), hh[key(i, k, i)])
        for i, j, k in triples:
            p, q, r = ratio(i, j, k), ratio(j, i, k), ratio(k, i, j)
            assert mul(p, r) == q
            wrong += mul(r, p) != q
            hh[j, k, i] = h[j, k, i]
            hh[i, j, k] = mul(q, hh[j, k, i])
            hh[i, k, j] = mul(inv[p], hh[i, j, k])
            assert mul(r, hh[j, k, i]) == hh[i, k, j]
            a, b, c = (conj(u[i], ff[i, j, k]), conj(u[j], ff[j, i, k]),
                       conj(u[k], ff[k, i, j]))
            assert word(a, f[i, k], c) == word(f[i, j], b, f[j, k])
            assert c == word(inv[f[i, k]], inv[a], f[i, j], b, f[j, k])
            count += 1
        assert hh == h
    assert wrong > 0
    return count, wrong


if __name__ == "__main__":
    print("Triangle assignments and accepted triples", triangle_check())
    print("Ordered triple identities and rejected order reversals", patch_checks())
