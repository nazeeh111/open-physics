"""Small exact tests of row formulas. These complement the proof and rank table."""
from itertools import combinations, permutations, product
from math import prod


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def bracket(s, t):
    # Independent entry-by-entry tensor product, without a sign shortcut.
    eps = ((0, 1), (-1, 0))
    return prod(eps[s >> i & 1][t >> i & 1] for i in range(3))


def sign_test():
    for s, t in product(range(8), repeat=2):
        check(bracket(s, t) == (-1)**s.bit_count()*int(s ^ t == 7), (s, t))
    check([bracket(7 ^ (1 << i), 1 << i) for i in range(3)] == [1, 1, 1], 'mixed sign')

    def entry(g, site, op):
        b = 1 << site
        return sum(x*y*bracket(i, (j ^ b) if op == 'L' else j)
                   *(int(bool(j & b)) if op == 'L' else 1-2*int(bool(j & b)))
                   for i, x in g.items() for j, y in g.items())
    for coeff in product(range(-1, 2), repeat=3):
        g = {7: 1, **{1 << j: x for j, x in enumerate(coeff)}}
        for i in range(3):
            check(entry(g, i, 'L') == -2*coeff[i], 'top')
    for edges in [(3, 5), (3, 5, 6), (3, 5, 4)]:
        check(entry(dict.fromkeys(edges, 1), 0, 'L') == 2, 'two edges')
    check(len({entry({3: 1, 4: 1}, i, 'Z') for i in range(3)}) > 1, 'mixed form')


def letter(mask, bit, op):
    # Each column is either zero or a single coordinate of coefficient one.
    b = 1 << bit
    if op == 'Q':
        return mask if not mask & b else None
    if op == 'N':
        return mask if mask & b else None
    if op == 'L':
        return mask-b if mask & b else None
    if op == 'U':
        return mask+b if not mask & b else None
    raise ValueError(op)


def columns(n, i, j, word):
    data = set()
    for s in range(1 << n):
        a = letter(s, j, word[1])
        if a is not None:
            b = letter(a, i, word[0])
            if b is not None:
                data.add((s, b))
    return data


def quartic():
    changes = 0
    for i, j in permutations(range(4), 2):
        a, b = 1 << i, 1 << j
        k, l = [m for m in (1, 2, 4, 8) if m not in (a, b)]
        expected = {
            'LL': {(a+b, 0), (a+b+k, k), (a+b+l, l), (15, k+l)},
            'NL': {(a+b, a), (a+b+k, a+k), (a+b+l, a+l), (15, 15-b)},
            'UL': {(b, a), (b+k, a+k), (b+l, a+l), (b+k+l, 15-b)},
            'UQ': {(0, a), (k, a+k), (l, a+l), (k+l, a+k+l)},
        }
        for op, entries in expected.items():
            check(columns(4, i, j, op) == entries, (op, i, j))
            changes += len(entries)
    return changes


def shifts():
    monomials = 0
    for n in (4, 5):
        for i, j in permutations(range(n), 2):
            for op, delta in [('UQ', -1), ('UL', 0), ('NL', 1)]:
                actual = [(t, s.bit_count()) for s, t in columns(n, i, j, op)]
                expected = [(t, t.bit_count()+delta) for t in range(1 << n)
                            if t & (1 << i) and not t & (1 << j)]
                check(sorted(actual) == expected, (n, i, j, op))
                monomials += len(actual)
    return monomials


def cancellations():
    def signs(s):
        return [(-1)**(s >> i & 1) for i in range(3)]
    for s in range(8):
        total = 1+sum(a*b for a, b in combinations(signs(s), 2))
        check(total == 4*int(s in (0, 7)), 'four-test projector')
    check(1+prod(signs(4)[:2]) == 2, 'two tests leave one singleton')
    # For a three-site power the tangent at 000 is supported on weights
    # zero and one. The reversed tangent spans precisely its complement.
    check({i for i in range(8) if i.bit_count() <= 1} ==
          {0, 1, 2, 4} == set(range(8)) - {7, 6, 5, 3}, 'opposite tangents')


def fixed_case():
    # The exterior bit at position 6 is fixed. Its excited row need not
    # vanish. The cylinder in the proof always prescribes this bit.
    f = {}
    for j in range(4):
        for c, z in enumerate([1, j, j, j*j]):
            f[(1 << (2+j))+c] = z
    row = {64+1: 1, 64+2: -1}
    count = 0
    for support in [()] + list(combinations(range(7), 2)):
        for ops in product('ULZ', repeat=len(support)):
            val = 0
            for k, z in f.items():
                for i, op in zip(support, ops):
                    if op == 'Z':
                        z *= (-1)**(k >> i & 1)
                    else:
                        k = letter(k, i, op)
                        if k is None:
                            break
                val += z*row.get(k, 0)
            check(val == 0, 'fixed-exterior row')
            count += 1
    check(count == 190, 'fixed-case products')


if __name__ == '__main__':
    sign_test()
    cancellations()
    fixed_case()
    print('64 bracket entries, all mixed signs and the four-term cancellation checked.')
    print('One fixed-site example, 190 images checked.')
    print(quartic(), 'ordered four-site coefficients checked.')
    print(shifts(), 'ordered layer contributions checked.')
