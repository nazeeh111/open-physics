"""Independent exact checker for the one-site omission theorem.
No solver or imported search code. Operators on the first qubit use I,X,Y,Z.
All dictionary entries represent integers. Products are homogeneous quadratics.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from fractions import Fraction
from pathlib import Path
import json

from linear import require, combine as sum_rows, put as add_to, Basis, certificate

def dual(u, v):
    z = {}
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            add_to(z, {('p', min(i,j), max(i,j)): 1}, x*y)
    return z

units = [[int(i == j) for j in range(5)] for i in range(5)]
unit = [1]*5
eigen = [[-1]*(i+1) + [1]*(4-i) for i in range(4)]
total = dual(unit, unit)
labels = range(4)
pairs = list(product(labels, repeat=2))
levels = range(7)

def moment(k, a, b, i, j):
    if a == b:
        if a == 'Y':
            a = b = 'X'
        return {(a, k, min(i,j), max(i,j)): 1}
    if (a,b) == ('Z','I'):
        i, j, a, b = j, i, b, a
    if (a,b) == ('I','Z'):
        return {('C', k, i, j): 1}
    return {}

# Products of literal Pauli matrices on basis bits. Phases are exponents of i.
def trace_half(word):
    ph = []
    for start in (0,1):
        bit, n = start, 0
        for op in reversed(word):
            if op in 'YZ':
                n += 2*bit
            if op == 'Y':
                n += 1
            if op in 'XY':
                bit = 1-bit
        if start == bit:
            ph.append(n % 4)
    return ph[0] if len(ph) == 2 and ph[0] == ph[1] else None

# Rest coefficient equals the sum of conjugation signs over all rest strings
# of a given output weight. A representative input is X^k I^(6-k).
def build_table():
    table = [Counter() for k in levels]
    for word in product('IXYZ', repeat=6):
        weight = sum(op!='I' for op in word)
        for k in levels:
            table[k][weight] += (-1)**sum(op in 'YZ' for op in word[:k])
    return table

table = build_table()

@lru_cache(None)
def transition(q, w, i, j, a, b):
    # 128 times a real transition moment. Read XY after multiplying by -i.
    z = {}
    for r, s in product('IXYZ', repeat=2):
        exponent = trace_half((r, a, s, b))
        if exponent is None:
            continue
        exponent -= int((a,b) == ('X','Y'))
        if exponent % 2:
            continue
        for k in levels:
            flip = (q == 'U') * (k + int(s!='I'))
            sign = (-1)**((exponent//2 + flip) % 2)
            add_to(z, moment(k, r, s, i, j), sign*table[k][w])
    return z

def relations():
    for i, j in pairs:
        for a,b in product('IZ', repeat=2):
            u = eigen[i] if a == 'Z' else unit
            v = eigen[j] if b == 'Z' else unit
            yield sum_rows((1,moment(0,a,b,i,j)),(-1,dual(u,v)))
        for w in levels:
            for a, b in ('II','IZ','ZI','ZZ','XX','XY'):
                # Equality of expectations on all detected marked words
                # also constrains correlations with unrestricted expectations.
                r = moment(w, a, b, i, j)
                x, y = w+(a!='I'), w+(b!='I')
                if x <= 2 and (a,w) != ('Z',0):
                    yield sum_rows((1,r), (-1,moment(w,a,b,0,j)))
                if y <= 2 and (b,w) != ('Z',0):
                    yield sum_rows((1,r), (-1,moment(w,a,b,i,0)))
                s = transition('B',w,i,j,a,b)
                if i == j:
                    yield sum_rows((1,s), (-128,r))
                    if x % 2 == 0 or y % 2 == 0:
                        yield transition('U',w,i,j,a,b)
                elif min(x,y) <= 2:
                    yield s

@lru_cache(None)
def constraints():
    E = Basis()
    for row in relations():
        E.insert(row)
    require(len(E.pivots) == 232, "relation rank")
    return E

def lower_tests(t):
    lo, hi, den = t
    for i, a in enumerate(units):
        for j, b in enumerate(units):
            yield f'g{i}{j}', dual(a,b)
        yield f'b{i}', dual([-2,-2,0,2,2], a)
    low = [den*v-lo for v in units[2]]
    high = [hi-den*v for v in units[2]]
    for i, a in enumerate(units):
        yield f'l{i}', dual(low,a)
        yield f'h{i}', dual(high,a)
    yield 'quad', dual(low,high)
    yield 'var', dual([hi+den*v for v in units[2]],high)
    for q, w, (i,j) in product('BU',levels,pairs):
        for s in range(2):
            yield f'{q}{w}{i}{j}{s}', sum_rows(
                (1, transition(q,w,i,j,'X','X')),
                ((-1)**s, transition(q,w,i,j,'X','Y')))

def positive_row(test, tests):
    if isinstance(test, str):
        require(test in tests, "bad inequality")
        return tests[test]
    key, direction = test
    require(all(type(t) is int for t in direction), "integer directions required")
    if key == 'g':
        require(len(direction) == 5, "bad spacing vector")
        return dual(direction, direction)
    if key[0] in 'AX':
        require(len(key)==2 and int(key[1]) in levels, "bad weight")
        ops = [(a,i) for a in ('IZ' if key[0]=='A' else 'X') for i in labels]
        def entry(m,n):
            a,i = ops[m]
            b,j = ops[n]
            return moment(int(key[1]), a,b,i,j)
    else:
        q,w,i,j = key
        w,i,j = map(int,(w,i,j))
        require(q in ('B','U') and w in levels and (i,j) in pairs, "bad transition")
        ops = 'IZ'
        def entry(m,n):
            return transition(q,w,i,j,ops[m],ops[n])
    require(len(ops)==len(direction), "bad dimension")
    z = {}
    for m,n in product(range(len(ops)), repeat=2):
        add_to(z,entry(m,n),direction[m]*direction[n])
    return z

def verify(t, tests):
    require(len(t)==3 and all(type(x) is int for x in t) and
            0<=t[0]<t[1]<=t[2], "bad interval")
    available = dict(lower_tests(t))
    rows = [positive_row(key, available) for key in tests]
    _, z = certificate(constraints(),total,rows)
    print('excluded',t,'tests',len(rows),'bits',
          max(abs(n).bit_length() for n in z.values()),flush=True)
    return z


def check_intervals(data):
    end = Fraction(0)
    for obj in data:
        l,h,d = obj['interval']
        require(Fraction(l,d)==end,"missing interval")
        verify(obj['interval'],obj['tests'])
        end = Fraction(h,d)
    require(end == Fraction(651,1000),"wrong upper endpoint")


if __name__ == '__main__':
    check_intervals(json.loads(Path(__file__).with_name('gap.json').read_bytes()))
