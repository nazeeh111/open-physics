"""Verify the graded film by Cartesian moments and positive square quadrature.

Requires Python 3.11+, with assertions enabled. This uses the independent
unweighted skeleton, power conversion and quadrature in checks/. No input
from proofs/curved.py, its traces or an optimizer is used here.
"""
from fractions import Fraction
from itertools import permutations, product
from math import lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'checks'))
import area_independent as a
import box_quadrature as box


def patches(n):
    for i, j in a.triangle(n - 1):
        yield [(6*i + h, 6*j + k) for h, k in a.triangle(6)]
        if i + j < n - 1:
            yield [(6*(i+1) - h, 6*(j+1) - k) for h, k in a.triangle(6)]


def read(path):
    data = json.loads(path.read_text())
    q, n = data['scale'], data['subdivisions']
    assert type(q) is int and q > 0 and q % 4 == 0
    assert type(n) is int and n > 0 and data['degree'] == 6
    assert len(data['fans']) == 8
    keys = a.triangle(6*n)
    entries = []
    for (x, normal, left, right), controls in data['fans']:
        assert all(len(v) == 3 and all(type(t) is int for t in v)
                   for v in controls)
        x = tuple(x)
        assert a.site(a.add(x, normal)) in a.sites[2:]
        entries.append((x, normal, left, right, dict(zip(keys, controls, strict=True))))
    return q, n, entries


def polynomial(P, T, q, direction, shift):
    Q = lcm(q, shift.denominator) if (1, 1) in T else q
    factor = Q // q
    X = [a.poly({ij: P[v][k]*factor + (int(Q*shift)*direction[k] if v == (1, 1) else 0)
                 for ij, v in zip(a.triangle(6), T, strict=True)})
         for k in a.axes]
    J = a.jacobian(X)
    cone = a.combine(*[(1, a.prod(f, g)) for f, g in zip(X, J)])
    return Q, J, cone


def orbit(entry):
    x, normal, left, right, _ = entry
    for perm in permutations(a.axes):
        odd = (perm[1] - perm[0]) % 3 != 1
        for signs in product((-1, 1), repeat=3):
            def rot(v, signs=signs, perm=perm):
                return tuple(signs[i] * v[perm[i]] for i in a.axes)
            y = a.site(a.add(rot(x), (2*odd,)*3))
            d = rot(normal)
            e, f = frozenset(map(rot, left)), frozenset(map(rot, right))
            flipped = (signs[0]*signs[1]*signs[2] < 0) != odd
            tag = (y, d, f, e) if flipped else (y, d, e, f)
            yield tag, rot, e, f


def multiplicities(entries):
    unused = a.skeleton()
    weights = []
    for entry in entries:
        reached = set()
        for tag, _, _, _ in orbit(entry):
            y, d, e, f = tag
            reached.add(tag)
            reached.add((a.site(a.add(y, d)), a.mul(-1, d),
                         frozenset(a.sub(v, d) for v in f),
                         frozenset(a.sub(v, d) for v in e)))
        assert reached <= unused and len(reached) % 2 == 0
        unused -= reached
        weights.append(len(reached) // 2)
    assert not unused and sum(weights) == 276
    return weights


def correction(q, n, entries, weights):
    base = slope = Fraction()
    for (x, d, _, _, P), w in zip(entries, weights, strict=True):
        if x not in a.sites[:2]:
            continue
        for T in patches(n):
            Q, J, cone = polynomial(P, T, q, d, Fraction())
            base += w * a.integral(cone, 16) / (3*Q**3)
            if (1, 1) in T:
                # The interior Bernstein basis function vanishes on the
                # boundary. Integration by parts gives variation B d.J.
                B = a.poly({ij: int(ij == (1, 1)) for ij in a.triangle(6)})
                proj = a.combine(*zip(d, J))
                slope += w * a.integral_pair(B, proj, 16) / Q**2
    assert slope > 0
    return (2 - base) / slope


def seams(q, n, entries, shift):
    Q = lcm(q, shift.denominator)
    controls = {}
    label_index = {}
    for entry in entries:
        x, d, _, _, P = entry
        corrected = {k: a.add(a.mul(Q // q, v),
                               a.mul(int(Q*shift) if k == (1, 1) and x in a.sites[:2] else 0, d))
                     for k, v in P.items()}
        for (y, normal, _, _), rot, e, f in orbit(entry):
            labels = [tuple(a.add(y, t) for t in group)
                      for group in ((a.zero, normal), e, f)]
            # There are seven nonempty subsets of the three labels.
            table = {}
            for active in product((0, 1), repeat=3):
                if not any(active):
                    continue
                selected = [g for b, g in zip(active, labels) if b]
                low = min(v for g in selected for v in g)
                base = a.sub(low, a.site(low))
                ids = []
                for g in selected:
                    item = tuple(sorted(a.sub(v, base) for v in g))
                    ids.append(label_index.setdefault(item, len(label_index)))
                table[active] = ids, a.mul(Q // 2, a.sub(y, base))
            for (i, j), v in corrected.items():
                coeff = (6*n-i-j, i, j)
                ids, origin = table[tuple(int(t != 0) for t in coeff)]
                key = tuple(sorted(zip(ids, (t for t in coeff if t), strict=True)))
                value = a.add(origin, rot(v))
                assert controls.setdefault(key, value) == value, 'inconsistent trace'
    k = 6*n - 1
    expected = 46 + 92*k + 54 + 276*k + 276*k*(k-1)//2
    assert len(controls) == expected
    return expected


def main():
    if not __debug__:
        raise SystemExit('Enable assertions')
    q, n, entries = read(HERE / 'graded66.json')
    weights = multiplicities(entries)
    shift = correction(q, n, entries, weights)
    print('shift', shift, flush=True)
    count = seams(q, n, entries, shift)
    print('oriented fans 552, symbolic controls', count, 'weights', *weights, flush=True)
    V = [Fraction(), Fraction()]
    margin = Fraction(1)
    lo = hi = N = 0
    for number, ((x, d, _, _, P), w) in enumerate(zip(entries, weights, strict=True), 1):
        k = int(x not in a.sites[:2])
        for T in patches(n):
            Q, J, cone = polynomial(P, T, q, d, shift if k == 0 else Fraction())
            other = a.combine((-1, cone), *[(d[i]*Q//2, J[i]) for i in a.axes])
            for side, field in [(k, cone), (1, other)]:
                v, delta = a.volume(field, Q)
                V[side] += w*v
                margin = min(margin, delta)
            lower, upper = box.area(J, Q)
            lo += w*lower
            hi += w*upper
            N += w
        print('orbit', number, 'through patch', N, flush=True)
    assert V == [2, 6] and N == 276*n**2
    print('cubature orders and rectangle counts', sorted(box.stats.items()))
    print('physical patches', N, 'volumes', *V,
          'cone coefficients above', int(margin*10**12)-1, '/ 10^12')
    lo /= 4
    hi /= 4
    unit = 10**24
    print('mean full area x 10^24 between', int(lo*unit), 'and', -(-hi*unit//1))
    assert hi - lo < Fraction(1, 10**21)
    assert Fraction(528833, 100000) < lo < hi < Fraction(5288338993088, 10**12)


if __name__ == '__main__':
    main()
