#!/usr/bin/env python3
"""Exact finite tests for infrared-tests.tex. Python standard library only.

The cubical enumeration checks the signed coefficients with no gauge Monte
Carlo. The finite moment interpolation uses rational arithmetic on a fixed
grid. Neither finite test asserts a continuum gap or convergence theorem.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def shift(v, i, a):
    return tuple(x + a * (j == i) for j, x in enumerate(v))


def boundary(centers):
    result = set()
    for c in centers:
        result.symmetric_difference_update(
            shift(c, i, a) for i in range(3) for a in (-1, 1))
    return result


def incident(v, eta):
    weights = {}
    for offset, w in ((0, F(1)), (2, eta)):
        if w:
            for shape in set(permutations((offset, 1, 1))):
                for signs in product((-1, 1), repeat=3):
                    p = add(v, tuple(a*b for a, b in zip(shape, signs)))
                    weights[p] = w
    return weights


def links(face):
    """Unoriented edges of a face, given by their doubled midpoints."""
    return {shift(face, i, k) for i in range(3) if face[i] % 2 for k in (-1, 1)}


def cluster_choices(root, count):
    clusters = {frozenset([root])}
    for _ in range(count-1):
        clusters = {c.union([y]) for c in clusters for x in c
                    for i in range(3) for a in (-2, 2)
                    if (y := shift(x, i, a)) not in c}
    return clusters


def signed_surface_sum(test, size, coeff):
    axis, = [i for i in range(3) if not test[i] % 2]
    clusters = set()
    for sign in (-1, 1):
        clusters.update(cluster_choices(shift(test, axis, sign), size))
    score = F(0)
    plus = minus = 0
    for c in clusters:
        faces = boundary(c)
        if test not in faces or len(faces) != 4*size + 2:
            continue
        # Check the sphere contraction order by edge and vertex counts.
        edges = Counter(e for p in faces for e in links(p))
        assert set(edges.values()) == {2}
        vertices = {shift(e, i, a) for e in edges
                    for i in range(3) if e[i] % 2 for a in (-1, 1)}
        assert len(vertices) - len(edges) == 2-len(faces)
        for pair in combinations(sorted(faces - {test}), 2):
            weight = coeff[pair]
            plus += int(weight > 0)
            minus += int(weight < 0)
            score += weight
    return plus, minus, score


def wilson():
    # Doubled coordinates. Face with one even entry has that entry normal.
    endpoints = ((-2, -2, 0), (2, 2, 0), (2, -2, 0), (-2, 2, 0))
    test = (1, -1, 0)
    for eta in (F(0), F(1, 100), F(1), F(5, 3)):
        sets = [incident(v, eta) for v in endpoints]
        d = defaultdict(F)
        h = defaultdict(F)
        for sign, x, y in ((1, sets[0], sets[1]), (-1, sets[2], sets[3])):
            assert not (x.keys() & y.keys())
            for p, w in x.items():
                h[p] += sign*w
                for q, z in y.items():
                    d[tuple(sorted([p, q]))] += sign*w*z
            for p, w in y.items():
                h[p] += sign*w
        norm2 = sum(w*w for w in d.values())
        assert norm2 == 2*((12+24*eta**2)**2-32*eta**4)
        a = defaultdict(F)
        for (p, q), w in d.items():
            if eta == 0 or test in (p, q):
                assert links(p).isdisjoint(links(q))
            if links(p) & links(q) and w:
                assert all(e[:2] == (0, 0) for e in links(p) & links(q))
                assert 0 in p[:2] and 0 in q[:2]
            a[p] += w
            a[q] += w
        assert all(a[p] == (12+24*eta)*h[p] for p in a.keys() | h.keys())
        pl, mi, score = signed_surface_sum(test, 1, d)
        assert score == 2*eta**2 and 8*score/2**10 == eta**2/64
        # Reconstruct the complete plaquette band coefficient by all cubes
        # containing two oppositely occupied faces, without orbit reduction.
        support = {p for pair, w in d.items() if w for p in pair}
        cubes = {shift(p, i, a) for p in support for i in range(3)
                 if p[i] % 2 == 0 for a in (-1, 1)}
        band = defaultdict(F)
        for c in cubes:
            faces = boundary([c])
            for pair in combinations(sorted(faces), 2):
                if (weight := d[pair]):
                    for face in faces.difference(pair):
                        band[face] += weight / 128
        assert sum(w*w for w in band.values()) == 5 * eta**4 / 2048
        assert sum(bool(w) for w in band.values()) == (28 if eta else 0)
        for face, w in list(band.items()):
            for i in (0, 1):
                assert band[shift(face, i, -2*face[i])] == -w
        print(f"eta={eta}, norm^2={norm2}, cube score={score}")
        if eta == 0:
            outside = (-1, -1, 2)
            for j in (1, 2):
                assert signed_surface_sum(outside, j, d) == (0, 0, 0)
            pl, mi, score = signed_surface_sum(outside, 3, d)
            assert (pl, mi, score) == (18, 9, 9)
            assert 8 * score / 2**26 == F(9, 2**23)
            print(f"connected 3-cube counts {pl} - {mi} = {score}")


def mul(a, b):
    c = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def combine(*pairs):
    v = defaultdict(F)
    for x, c in pairs:
        for n, w in c.items():
            v[n] += w*x
    return dict(v)


def moments():
    # Integer exponents n index masses s=4^n. Divide log moments by log(4).
    q = F(4)
    phi = [F(1)]
    exponents = range(-1, 4)
    for j in exponents:
        for _ in range(2):
            phi = mul(phi, [1, -q**(-j)])
    inv = [F(1)]
    for n in range(1, 6):
        inv.append(-sum(inv[n-i]*phi[i] for i in range(1, n+1)))
    assert mul(inv, phi)[:len(inv)] == [1]+[0]*(len(inv)-1)
    def check(d):
        for j in exponents:
            for h in [0, 1]:
                assert sum(w * q**(j*n)*n**h for n, w in d.items()) == 0
    D = {}
    for k in range(1, 4):
        # Laurent coefficients of z^{-k} Phi sum_{i<k} b_i z^i.
        dk = {i-k: w for i, w in enumerate(mul(phi, inv[:k])) if w}
        assert [n for n in dk if n < 0] == [-k] and dk[-k] == 1
        check(dk)
        D = combine((1, D), (F(1, (k+1)**2), dk))
    def probe(d, t):
        # Exponential test f_t(s)=2^(-8t sqrt(s)).
        return sum(w*F(1, 2**(t*(2**(3+n)))) for n, w in d.items())
    C = dict(enumerate(phi))
    H = dict(enumerate(phi, 1))
    check(C)
    check(H)
    a, b, y = (probe(d, 1) for d in (C, H, D))
    c, d, z = (probe(d, 2) for d in (C, H, D))
    det = a*d-b*c
    assert det
    corrected = combine((1, D), ((b*z-d*y)/det, C), ((c*y-a*z)/det, H))
    check(corrected)
    assert probe(corrected, 1) == probe(corrected, 2) == 0
    assert all(corrected[-k] == F(1, (k+1)**2) for k in range(1, 4))
    assert sum(w*q**(-2*n) for n, w in corrected.items()) != 0
    mass = sum(w for w in corrected.values() if w > 0)
    assert mass == -sum(w for w in corrected.values() if w < 0)
    print("exact zero moments and log moments j=-1,...,3; two extra tests")
    print("positive low tail intact, inverse moment j=-2 distinguished")


def shear():
    # Difference of rank-one direction matrices n_+n_+^t - n_-n_-^t.
    basis = list(combinations(range(4), 2))
    def contraction(i, j):
        def matrix(i, sign):
            a, b = i
            n = (0, 1, sign, 0)
            return [n[a]*(x == b)-n[b]*(x == a) for x in range(4)]
        return sum(F(s*x*y, 2) for s in (-1, 1)
                   for x, y in zip(matrix(i, s), matrix(j, s)))
    nonzero = {(i, j): contraction(i, j) for i, j in combinations(basis, 2)
               if contraction(i, j)}
    assert nonzero == {((0, 1), (0, 2)): 1, ((1, 3), (2, 3)): 1}
    print("electric and magnetic mixed shear terms both positive")


if __name__ == "__main__":
    wilson()
    moments()
    shear()
    print("all exact finite checks passed")
