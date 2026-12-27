"""Check physical identities on Gaussian integers and on the Steane code."""
from itertools import combinations, product
from math import comb

SITES = frozenset(range(7))
P = [frozenset(u) for u in combinations(sorted(SITES), 2)]
C = [frozenset(u) for u in combinations(sorted(SITES), 3)]
BITS = range(128)
# A Gaussian integer is a pair of unbounded Python integers.
ZERO = (0, 0)


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def plus(x, y):
    return (x[0]+y[0], x[1]+y[1])


def times(x, y):
    return (x[0]*y[0]-x[1]*y[1], x[1]*y[0]+x[0]*y[1])


def bar(x):
    return (x[0], -x[1])


def total(seq):
    value = ZERO
    for u in seq:
        value = plus(value, u)
    return value


def bits(t):
    return sum(1 << i for i in t)


def fixed(t, direction=0):
    m = bits(t)
    return (((m*29 + m*m + direction) % 19) - 10, ((m**3+7*direction) % 13) - 5)


def matrix(c):
    # Direct set differences determine the entries of K and H.
    H = {(i, p): c.get(p | {i}, ZERO) for i in SITES for p in P}
    K = {(p, q): c.get(SITES-p-q, ZERO) for p in P for q in P}
    for p, q in product(P, repeat=2):
        actual = total(times(K[p, e], bar(K[q, e])) for e in P)
        g = total(times(bar(H[i, p]), H[i, q]) for i in SITES)
        j = total(times(bar(H[i, p]), H[i, q]) for i in SITES for _ in p & q)
        if p == q:
            expect = total(times(v, bar(v)) for t, v in c.items() if t.isdisjoint(p))
            check(j == plus(g, g), 'diagonal selectors')
        elif p.isdisjoint(q):
            expect = g
            check(j == ZERO, 'disjoint selectors')
        else:
            a, b = next(iter(p-q)), next(iter(q-p))
            hh = total(times(H[b, e], bar(H[a, e])) for e in P)
            expect = plus(hh, times((-1, 0), g))
            check(j == g, 'adjacent selectors')
        check(actual == expect, ('pair matrix', p, q))


def transitions(c):
    x = {SITES-t: v for t, v in c.items()}
    x[frozenset()] = (1, 0)
    y = {frozenset(i for i in SITES if t & (1 << i)): fixed({i for i in SITES if t & (1 << i)}, 3)
         for t in BITS}
    for p in P:
        raised = total(times(v, bar(y[u | p])) for u, v in x.items() if not u & p)
        down = total(times(v, bar(y[u-p])) for u, v in x.items() if p <= u)
        check(raised == plus(bar(y[p]), total(times(c[p | {i}], bar(y[SITES-{i}]))
                                              for i in SITES-p)), 'raising both')
        check(down == total(times(c[SITES-p-q], bar(y[q])) for q in P if not p & q),
              'lowering both')
        for i in p:
            j = next(iter(p-{i}))
            actual = total(times(v, bar(y[u | {i}])) for u, v in x.items() if not u & p)
            predicted = plus(bar(y[frozenset([i])]),
                             total(times(c[p | {k}], bar(y[SITES-{j,k}])) for k in SITES-p))
            check(actual == predicted, 'controlled raising')


def steane():
    # Nonzero columns of a parity check matrix are the integers 1,...,7.
    zero = {sum(1 << i for i in SITES if ((i+1) & j).bit_count() % 2) for j in range(8)}
    one = {x ^ 127 for x in zero}
    check(len(zero) == len(one) == 8 and zero.isdisjoint(one), 'logical pair')
    checks = 0
    for f, g in product(BITS, repeat=2):
        if (f | g).bit_count() <= 2:
            for a, b in product((zero, one), repeat=2):
                s = sum((-1)**((g & t).bit_count()) for t in b if t ^ f in a)
                check(s == (8 if a == b and f == g == 0 else 0), 'Steane compression')
            checks += 1
    check(checks == 211, 'all tests')
    check(sum(m.bit_count() == 6 for m in one) == 0 and 127 in one, 'opposite endpoint')
    return checks


def enumerators():
    for n, l in product(range(1, 5), range(8)):
        def k(j):
            return sum((-1)**i * comb(l, i) * comb(7-l, j-i) * 3**(j-i)
                       for i in range(j+1))
        check((1+(-1)**l)*(3+k(2)) == (384 if l == 0 else 128 if l == 2 else 0),
              'spin identity')
        left = 2*sum(m*(n*k(j)-128*(j == l)) for j, m in enumerate((5, 2, 1)))
        right = 128*[3*n-10, 3*n-4, n-2, n, 0, 0, 0, 0][l]
        right += 4*n*(-1)**l*(k(0)+k(1))
        check(left == right, 'enumerator relation')


if __name__ == '__main__':
    for mode in (0, 1):
        c = {t: fixed(t, mode) for t in C}
        matrix(c)
        transitions(c)
    enumerators()
    print('Verified two complex arrays, 882 matrix entries, 168 transitions,',
          'all transform columns and', steane(), 'Steane tests.')
