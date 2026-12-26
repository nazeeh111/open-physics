"""Independent bounded checks. Run with python3 -IB check.py (without -O).

Numbers in the complex tests use small Gaussian integers with dyadic inverses.
All comparisons are exact. No non-dyadic normalizing constants are evaluated.
"""
from itertools import combinations, permutations, product
from math import prod

assert __debug__
sites = tuple(range(1, 8))
bit = {i: 1 << (i-1) for i in sites}
cube = range(128)
C = 127


def parity(v):
    return v.bit_count() % 2


def h(u, t):
    return sum(bit[i] for i in sites if parity(i & u) != t)


tau = {h(u, t): (-1)**t for u in range(8) for t in (0, 1)}
H = sorted(tau)
assert len(H) == 16
assert len({a ^ b for a in H for b in [0, *bit.values()]}) == 128


def classify():
    # Count neighbours at each weight in the radius-one partition.
    count = [1, 0]
    for t in range(1, 7):
        num = sum(g.bit_count() == t for g in cube) - count[t] - (8-t)*count[t-1]
        assert num % (t+1) == 0
        count.append(num // (t+1))
    assert count == [1, 0, 0, 7, 7, 0, 0, 1]
    triples = [g for g in cube if g.bit_count() == 3]
    pairs = {g for g in cube if g.bit_count() == 2}
    def systems(todo, picked):
        if not todo:
            yield picked
            return
        first = min(todo)
        for tr in triples:
            if tr & first != first:
                continue
            covered = {p for p in pairs if tr & p == p}
            if covered <= todo:
                yield from systems(todo - covered, picked + (tr,))
    candidates = set()
    for lines in systems(pairs, ()):
        assert len(lines) == 7
        fourth = [v for v in cube if v.bit_count() == 4 and
                  all((v & tr) != tr for tr in lines)]
        assert set(fourth) == {C ^ tr for tr in lines}
        support = frozenset([0, C, *lines, *fourth])
        assert min((a ^ b).bit_count() for a, b in combinations(support, 2)) == 3
        candidates.add(support)
    images = {frozenset(sum(bit[p[i-1]] for i in sites if g & bit[i]) for g in H)
              for p in permutations(sites)}
    assert len(candidates) == 30 and candidates == images
    print("Through zero: 30 perfect supports, all site permutations of H")


# Generate physical Pauli columns with Y|0> = i|1>, Y|1> = -i|0>.
def pauli(word):
    flip = sum(bit[i] for i, w in zip(sites, word) if w in 'XY')
    phases = tuple(prod((1, 1j, -1, -1j)[
        {'I': 0, 'X': 0, 'Y': (3 if g & bit[i] else 1),
         'Z': (2 if g & bit[i] else 0)}[w]] for i, w in zip(sites, word))
                   for g in cube)
    return (flip, phases)


errors = {''.join(w): pauli(w) for w in product('IXYZ', repeat=7) if w.count('I') >= 5}
assert len(errors) == 211
family = [e for w, e in errors.items() if w.count('I') >= 6 and 'Z' not in w]
assert len(family) == 15


def dot(x, y):
    return sum(a.conjugate() * y.get(g, 0) for g, a in x.items())


def act(e, y):
    f, p = e
    return {g ^ f: v * p[g] for g, v in y.items()}


def gram(vectors, scale):
    for i, a in enumerate(vectors):
        for j, b in enumerate(vectors):
            assert dot(a, b) == (scale if i == j else 0)


def inv(z):
    # Avoid floating-point complex division by using conjugation.
    n = (z.conjugate()*z).real
    assert 1 <= n <= 2**16 and 2**16 % n == 0
    return z.conjugate() * (1/n)


def sign(g, i):
    return -1 if g & bit[i] else 1


def lift(x, i, values):
    return {a ^ bit[i]: tau[a]*values[int(bool(a & bit[i]))]*inv(x[a].conjugate())
            for a in H}


def chars(x):
    # Pull physical cross equations back to character coordinates. For these
    # rows the nonzero columns are singleton pivots with magnitude 16.
    basis = {(r, i): {a: tau[a]**r*(sign(a, i) if i else 1) for a in H}
             for r in (0,1) for i in range(8)}
    gram(list(basis.values()), 16)
    for i in range(8):
        f = bit.get(i, 0)
        pivot = set()
        for e in errors.values():
            if e[0] != f:
                continue
            row = {}
            for label, v in basis.items():
                lifted = {a ^ f: v[a]*inv(x[a].conjugate()) for a in H}
                val = dot(x, act(e, lifted))
                if val:
                    assert val in (16, -16, 16j, -16j)
                    row[label] = val
            assert len(row) == 1
            pivot.update(row)
        assert set(basis) - pivot == {(1, 0), (1, i)}
    print("Character ranks 15 on H and 14 on each single-flip coset")


def split_checks(x):
    # Compare the Pauli expansion of each oriented matrix unit against
    # the alleged two coefficients directly, before imposing a kernel.
    tested = set()
    for j, k in combinations(sites, 2):
        i = j ^ k
        m = bit[j] | bit[k]
        for bj, bk in product((0, 1), repeat=2):
            mask = bj*bit[j] + bk*bit[k]
            aa = [a for a in H if a & m == mask and not a & bit[i]]
            assert len(aa) == 2
            a, b = aa
            K = [g for g in H if tau[g] == tau[a] and not g & bit[i]]
            assert b in K and len(K) == 4
            c, d = sorted(set(K) - set(aa))
            tested.add((i, tau[a], a, b))
            A = {q: x[q].conjugate() for q in K}
            B = {q: x[C ^ q].conjugate() for q in K}
            R = {q: A[q]*B[q] for q in K}
            for v0, v1 in [(1, 0), (0, 1)]:
                y = lift(x, i, (v0, v1))
                lhs = 0
                for sj, sk in product((0,1), repeat=2):
                    w = ['I']*7
                    w[j-1], w[k-1] = 'XY'[sj], 'XY'[sk]
                    e = errors[''.join(w)]
                    lhs += (-1j)**(sj+sk)*(-1)**(bj*sj+bk*sk)*dot(x, act(e, y))
                rhs = tau[a]*(v0*(R[a]+R[b])*inv(A[a])*inv(A[b])
                              - v1*(R[c]+R[d])*inv(B[c])*inv(B[d]))
                assert lhs == 4*rhs
    assert len(tested) == 84
    print("84 oriented Pauli matrix units checked on both coefficient columns")


def exponent(z):
    # Return log_2 of the squared magnitude, which is integral in this test.
    n = (z.conjugate()*z).real
    assert n > 0
    p, q = n.as_integer_ratio()
    assert p.bit_count() == q.bit_count() == 1
    return p.bit_length()-q.bit_length()


def biases():
    z = dict(zip(sites, (1+1j, -2, 2j, 1-1j, -1+1j, -2j, -1)))
    F = {g: -sum(exponent(z[j])*sign(g, j) for j in sites) for g in cube}
    for i, cancel in product(sites, (False, True)):
        j = 1 + (i % 7)
        def amp(a):
            phase = sign(C ^ a, j) if cancel and a & bit[i] else 1
            return phase*prod(z[l] for l in sites if a & bit[l])
        x = {a: amp(a).conjugate() for a in H}
        ratio = (-1 if cancel else 1)*z[i]**2
        y = lift(x, i, (1, ratio))
        assert all(dot(x, act(e, y)) == 0 for e in errors.values())
        for t in (1, -1):
            K = [a for a in H if tau[a] == t and not a & bit[i]]
            R = {a: amp(a)*amp(C ^ a) for a in K}
            zeros = sum(R[a]+R[b] == 0 for a, b in combinations(K, 2))
            assert zeros == (4 if cancel else 0)
            assert ratio**2 == prod(amp(C ^ a)*inv(amp(a)) for a in K)
        for v, s in [(x, 1), (y, -1)]:
            for g in v:
                assert exponent(v[g])-exponent(v[g ^ C]) == s*F[g]
            assert s*sum(F[g]*(a.conjugate()*a).real for g, a in v.items()) > 0
    print("14 biased complex cross-kernel examples, including 7 cancellation cases")


def orthogonality():
    # Pair-balanced x with unequal masses and independent phases.
    x = {a: (1j)**(a % 4) * 2**(min(a, a ^ C) % 3) for a in H}
    p = {a: tau[a]*inv(x[a].conjugate()) for a in H}
    for v in (x, p):
        gram([act(e, v) for e in family], dot(v, v))
    for i in sites:
        v = lift(x, i, (2+3j, 1-1j))
        assert sum(abs2(dot(p, act(e, v))) for e in family) == dot(v, v)*dot(p, p)
    print("Balanced unequal masses, both 15-column Grams and 7 Parseval tests")


def abs2(z):
    return (z.conjugate()*z).real


def sharp():
    A, B = [{h(u, t): 1 for u in range(8)} for t in range(2)]
    gram([A, B], 8)
    for v in (A, B):
        assert min((a ^ b).bit_count() for a, b in combinations(v, 2)) == 4
    for w, e in errors.items():
        G = tuple(dot(a, act(e, b)) for a, b in product([A, B], repeat=2))
        assert G == ((8, 0, 0, 8) if w == 'IIIIIII' else (0, 0, 0, 0))
    assert act(pauli("XXXIIII"), A) == B
    assert act(pauli("XXXIIII"), B) == A
    x = {g: 1 for g in H}
    y = dict(tau)
    gram([act(e, v) for v in (x, y) for e in family], 16)
    assert sum(abs2(dot(y, act(e, y))) for e in family) == 16**2
    print("210 scalar compressions, XXXIIII swaps basis states, full support saturates Bessel")


if __name__ == '__main__':
    classify()
    arbitrary = {a: (1j)**(a % 4)*(1+1j)**((3*a+1) % 6) for a in H}
    chars(arbitrary)
    split_checks(arbitrary)
    biases()
    orthogonality()
    sharp()
