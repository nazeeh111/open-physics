"""An independent cover test. Use row lattices of necessary phase relations.
The proof works by containment. A parametric torus may be larger than the
set being covered. Integer combinations certify containment, including signs.
"""
import json
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT/'checks'/'cases.json').read_bytes())


def require(ok, tag):
    if not ok:
        raise ValueError(tag)


def sub(x, a, y):
    return tuple(t-a*u for t, u in zip(x, y))


def hermite(v, n):
    """Use left-unimodular transformations, including on trailing columns."""
    v = list(v)
    k = 0
    for i in reversed(range(n)):
        while True:
            R = [j for j in range(k, len(v)) if v[j][i]]
            if not R:
                break
            j = min(R, key=lambda j: abs(v[j][i]))
            v[j], v[k] = v[k], v[j]
            if v[k][i] < 0:
                v[k] = tuple(-a for a in v[k])
            d = v[k][i]
            for j in range(len(v)):
                if j != k and v[j][i]:
                    v[j] = sub(v[j], v[j][i]//d, v[k])
            if all(not r[i] for r in v[k+1:]):
                k += 1
                break
    require(all(not any(a[:n]) for a in v[k:]), 'echelon tail')
    return v[:k], v[k:]


def annihilator(B):
    """The final rows give a Z-basis of the annihilator of the columns."""
    a = [tuple(v)+tuple(int(i == j) for j in range(len(B))) for i, v in enumerate(B)]
    n = len(B[0])
    h, z = hermite(a, n)
    Y = [t[n:] for t in z]
    require(all(sum(x*y for x, y in zip(v, w)) == 0
                for v in Y for w in zip(*B)), 'integer kernel')
    return Y


def basis(P):
    H, Z = hermite(P, 16)
    if any(v[-1] % 2 for v in Z):
        return None
    return tuple(u[:-1]+(u[-1] % 2,) for u in H)


def implies(H, row):
    w = row
    for t in H:
        j = max(i for i in range(16) if t[i])
        q, r = divmod(w[j], t[j])
        if r:
            return False
        if q:
            w = sub(w, q, t)
    return not any(w[:-1]) and not w[-1] % 2


def halves(H):
    """Split an even linear combination into the two possible half phases."""
    piv = {}
    for t in H:
        y = t
        while True:
            j = next((i for i, a in enumerate(y[:16]) if a % 2), None)
            if j is None:
                h = tuple(a//2 for a in y[:16])
                yield basis(H+(h+(F(y[-1], 2),),))
                yield basis(H+(h+(F(y[-1], 2)+1,),))
                return
            if j not in piv:
                piv[j] = y
                break
            y = sub(y, 1, piv[j])


def maps(S):
    # Choose the image of zero, then the images of the seven coordinate axes.
    S = tuple(S)
    idx = {s: i for i, s in enumerate(S)}
    weights = sorted(x.bit_count() for x in S)
    cards = [sum(t >> i & 1 for t in S) for i in range(7)]
    yield tuple(range(16))
    for t in S:
        V = [s ^ t for s in S]
        if sorted(x.bit_count() for x in V) != weights:
            continue
        w = [sum(x >> i & 1 for x in V) for i in range(7)]
        for h in permutations(range(7)):
            if any(cards[i] != w[j] for i, j in enumerate(h)):
                continue
            p = []
            for s in S:
                v = t ^ sum((1 << j) for i, j in enumerate(h) if s >> i & 1)
                if v not in idx:
                    break
                p.append(idx[v])
            if len(p) == 16:
                yield tuple(p)


def levels(S):
    B = [[2*((s >> i) & 1)-1 for i in range(7)] for s in S]
    A = [v+[x*y for x, y in combinations(v, 2)] for v in B]
    return list(zip(*annihilator(A)))


def necessary(S, L):
    """Group ordered edges by the two flipped bits and their source pattern."""
    edges = {}
    for i, j in combinations(range(16), 2):
        m = S[i] ^ S[j]
        require(m.bit_count() >= 2, 'no single bit transition')
        if m.bit_count() != 2:
            continue
        if S[i] & (m & -m):
            i, j = j, i
        edges.setdefault((m, S[i] & m), []).append((i, j))
    def eq(x, y):
        i, j = x
        k, l = y
        return tuple(int(t == i)+int(t == l)-int(t == j)-int(t == k)
                     for t in range(16))+(1,)
    branches = []
    for U in edges.values():
        if len(U) == 2:
            branches.append([(eq(*U),)])
        else:
            require(len(U) == 4 and len({frozenset((L[i], L[j])) for i, j in U}) == 1,
                    'four products')
            a, b, c, d = U
            branches.append([(eq(a, b), eq(c, d)), (eq(a, c), eq(b, d)), (eq(a, d), eq(b, c))])
    for p in product(*branches):
        yield tuple(r for pair in p for r in pair)


def constraints(S, L, chart, special):
    p, m, X = chart
    require(len(X) == len(S) and all(len(v) == 1+p+m and v[0] in (-1, 1) for v in X),
            'chart shape')
    tags = [tuple(v[1+p:]) for v in X]
    options = [(0,)*m] + [tuple(int(i == j) for j in range(m)) for i in range(m)]
    require(set(tags) == set(options), 'moduli')
    if special:
        a, b, c = (tags.index(v) for v in options)
        require(all(z == x+y for x, y, z in zip(L[a], L[b], L[c])), 'special levels')
    G = [(1,)+tuple(int(b) for b in format(i, '07b'))+tuple(x[1:1+p]) for i, x in zip(S, X)]
    Q = annihilator(G)
    signs = tuple(int(t[0] == -1) for t in X)
    return tags, [q+(sum(x*y for x, y in zip(q, signs)) % 2,) for q in Q]


def test(j):
    S = DATA['sets'][j]
    L = levels(S)
    if j < 7:
        require(any((S[i] ^ S[k]).bit_count() == 1 and
                    all(8*(row[i]+row[k]) == sum(row) for row in zip(*L))
                    for i, k in combinations(range(16), 2)), 'rotation')
        return 0
    if j == 30:
        require(all((x ^ y).bit_count() >= 3 for x, y in combinations(S, 2)), 'distance')
        return 0
    tests = [constraints(S, L, w, j == 7) for i, k, *w in DATA['charts'] if i == j]
    pool = set()
    def stream():
        for perm in maps(S):
            inv = [perm.index(i) for i in range(16)]
            for tags, Q in tests:
                require(j != 7 or perm == tuple(range(16)), 'special permutation')
                require(all(tags[i] != tags[k] or L[perm[i]] == L[perm[k]]
                            for i, k in combinations(range(16), 2)), 'permuted amplitudes')
                z = basis(tuple(tuple(q[i] for i in inv)+(q[-1],) for q in Q))
                require(z is not None, 'translated torus')
                if z not in pool:
                    pool.add(z)
                    yield z
    images = stream()
    verified = set()
    def cover(H):
        if H is None or H in verified:
            return
        children = list(halves(H))
        if children:
            for b in children:
                require(H != b, 'proper half')
                cover(b)
        else:
            def matches(Q):
                return (H == Q if len(Q) == len(H) else
                        (len(H) > len(Q) and all(implies(H, r) for r in Q)))
            if not any(matches(q) for q in pool):
                if not any(matches(q) for q in images):
                    require(any(all(implies(H, r) for r in q) for q in pool), (j, H))
        verified.add(H)
    n = 0
    for E in ([()] if j == 7 else necessary(S, L)):
        n += 1
        cover(basis(E))
    return n


def main():
    n = sum(test(j) for j in range(31))
    require(n == 963, 'matching alternatives')
    print('Independent character-lattice check passed on', n, 'alternatives.')


if __name__ == '__main__':
    main()
