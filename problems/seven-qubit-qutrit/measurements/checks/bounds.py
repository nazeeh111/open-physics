"""Exact size, inequality, exceptional-case and Haar net checks."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def sidon():
    # In affine dimension ≤6 there are only 63 differences.
    check(comb(13, 2) > 63, 'affine dimension')
    # Otherwise change coordinates to include the origin and standard unit vectors.
    seed = [0]+[1 << j for j in range(7)]
    pool = [x for x in range(128) if x.bit_count() >= 4]
    counts = [0]*6

    def visit(current, possible, used):
        d = len(current)-8
        counts[d] += 1
        check(d < 5, 'found a 13-point set')
        for j, v in enumerate(possible):
            new = {x ^ v for x in current}
            if not (new & used):
                future = [y for y in possible[j+1:] if y ^ v not in used]
                visit(current+[v], future, used | new)

    visit(seed, pool, {a ^ b for a, b in combinations(seed, 2)})
    check(counts[-2] > 0 and not counts[-1], 'cap bound')
    print('Sidon completions from the affine frame at sizes 8 to 13', counts)


def exceptional():
    # Test each six-edge candidate. Bit masks mark endpoints.
    edges = [i for i in range(32) if i.bit_count() == 2]
    seen = 0
    for E in combinations(edges, 6):
        # Check that the six rows and the all-ones row have rank five mod 3.
        A = {}
        for y in (*E, 31):
            v = [y >> i & 1 for i in range(5)]
            for i, r in A.items():
                v = [(a-v[i]*b) % 3 for a, b in zip(v, r)]
            if any(v):
                j = next(i for i, x in enumerate(v) if x)
                A[j] = [x*v[j] % 3 for x in v]
        check(len(A) == 5, 'incidence rank')
        iso = sum(not any(w & (1 << j) for w in E) for j in range(5))
        triples = sum(not any(w & t == w for w in E)
                      for t in range(32) if t.bit_count() == 3)
        check(4*iso+3*triples <= 4, 'extra outcomes')
        seen += 1
    print('Five-bit graphs on six edges', seen)


def arithmetic():
    for h in range(1, 5):
        l = comb(15-3*h, 2)+3*(h-1)

        def difference(x):
            C = x*x+((1-x)**2/(h-1) if h > 1 else 0)
            return 2*Q(39, 40)**2*C-Q(3, 25)*(3+(12-3*h)*(x+Q(1, 40)))-Q(6*l, 1600)

        if h == 1:
            x = Q(1)
        else:
            D = difference
            b = (D(Q(1))-D(Q(-1)))/2
            twice_a = D(Q(1))+D(Q(-1))-2*D(Q(0))
            check(twice_a > 0, 'convexity')
            x = -b/twice_a
        check(Q(1, h) <= x <= 1 and difference(x) > 0, 'gap')
        print('Groups', h, 'pairs at most', l, 'minimizer', x, 'gap', difference(x))
    check(288*120**2 < (18*119)**2, 'exceptional tail')
    check(Q(1, 8) < (Q(1, 2)-Q(7, 64))**2, 'net radius')
    check(2**98 * comb(128, 12) * 129**28 * comb(127, 11)**3 < 4**(114*3), 'net size')
    check(2*4*3 > 3*7, 'missing four rows')
    print('Exceptional tail and Haar net bounds passed')


def simplex():
    for j in range(8):
        k = 21-4*j
        l = 8*j*j-80*j+189
        value = 10+4*k+2*l-4*(-1)**j*(1+k)
        check(value == 128*(3, 3, 1, 1, 0, 0, 0, 0)[j], 'enumerator coefficients')
    print('Eight enumerator coefficients passed')


if __name__ == '__main__':
    sidon()
    exceptional()
    arithmetic()
    simplex()
