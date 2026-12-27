"""Algebra checks and examples that must be rejected. No code is postulated."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
sys.path.insert(0, str(BASE.parent/'audit'))
import charts
import equator
import five
from charts import check, sign
from interpreter import Reader
from linear import Ring
from rows import System
from split import factors
from tori import DATA, constraints
from exterior import tables


def controls():
    rejected = []
    def reject(label, f):
        try:
            f()
        except (ValueError, ArithmeticError, StopIteration):
            rejected.append(label)
        else:
            raise ArithmeticError('incorrect acceptance at '+label)
    S, V = charts.read_cases()
    reject('distance', lambda: charts.edge(tuple(range(16))))
    reject('omitted chart', lambda: charts.covers(S[7], 7, []))
    reject('wrong row size', lambda: charts.diagonalize([(1, 0)], [0], 3))
    reject('matrix sign', lambda: constraints(S[7], [], (1, 0, [[0, 0]]*16), False))
    reject('positive variable with negative sign', lambda: Ring((1, 1, {}), ((0, 1, 1),)))
    reject('mixed relation', lambda: Ring((1, 1, {}), ((1, 1, 0),)))
    a = Ring((1, 0, {}), ())
    row = {(0, (0,)): 1, (0, (1,)): 1}
    reject('wrong sign in factor', lambda: a.quotient(row, (1, 0)))
    reject('division by identically zero', lambda: a.quotient(row, (0, 0)))
    check(a.quotient(row, (1, 1)) == {(0, (0,)): 1}, 'binomial')
    j, k, steps = json.loads((BASE.parent/'audit'/'guide.json').read_bytes())[0]
    def unexpected(*args):
        raise RuntimeError('terminal on damaged path')
    reject('empty guide', lambda: Reader(j, k, [], unexpected).run())
    reject('unproved branch', lambda: Reader(j, k, [['covered']], unexpected).run())
    reject('wrong rank', lambda: Reader(j, k, [['dimension']], unexpected).run())
    reject('false square', lambda: Reader(j, k, [['square', [2]+[0]*10]], unexpected).run())
    reject('bad basis', lambda: list(tables('space 104020 4 80 9')))
    check(steps and j == 7 and k == 0 and DATA['sets'][7] == list(S[7]), 'positive case')
    # The terms on different unknowns must be divided by a common factor.
    r = {((0, 1), (0, 0)): 1, ((0, 1), (1, 0)): 1, ((0, 2), (1, 0)): -1}
    check(len(equator.strip(r)) == 3, 'partial factor must remain')
    B = System(S[7], V[7, 0])
    e = (1,)+(0,)*9
    q = {(3, e): 1, (3, B.zero): -1}
    check(any(a[-1] == 0 and len(b) == 1 for a, b in factors(B, q)), 'factor branch')
    check(not five.full({0, 1, 2, 3}, -1, {0}), 'unjustified commuting test')
    check(five.full({0, 1, 2, 3}, -1, {0, 1, 2}), 'joint eigenbasis')
    print('Rejected', len(rejected), 'damaged inputs or invalid steps.')


def direct(A, B, C, mask):
    # Physical Paulis X^f Z^t times their standard phases. The scalar
    # contractions with (iY)^7 have no complex conjugates.
    D = [0]*128
    for f, t in product(range(128), repeat=2):
        if f | t != mask:
            continue
        def act(M):
            return {i ^ f: sign(t & i)*x for i, x in M.items()}
        for a, b, c in ((A, B, C), (B, C, A), (C, A, B)):
            Ec = act(c)
            h = sign(f & t)*sum(sign(i)*b[i]*Ec.get(127 ^ i, 0) for i in b)
            for i, u in act(a).items():
                D[i] += h*u
    return D


def count_bits(A, B, C, mask):
    def m(p, q, r):
        return 0 if p & ~mask else (1 << p.bit_count())*sign(q)*sign(r & mask)
    D = [0]*128
    for i, j, k in product(A, B, C):
        t = (i & j) | (j & k) | (i & k)
        a, b, c = t ^ i, t ^ j, t ^ k
        if (a | b | c) == 127:
            h = m(a, b, c)+m(b, c, a)+m(c, a, b)
            D[t] += sign(t)*h*A[i]*B[j]*C[k]
    return D


def contractions():
    # By multilinearity it suffices to check all eight ways of choosing
    # real and imaginary parts of three Gaussian integer columns.
    def column(r, s):
        return {(17*j+31*r+7*s) % 128: ((j*j+5*j+2*r+4*s) % 11)-5
                for j in range(14)}
    counts = Counter()
    for tags in product(range(2), repeat=3):
        A, B, C = [column(i, k) for i, k in enumerate(tags)]
        for x, y in combinations(charts.BITS, 2):
            mask = x | y
            W = direct(A, B, C, mask)
            check(W == count_bits(A, B, C, mask), 'local contraction')
            counts[mask] += sum(int(v != 0) for v in W)
    check(len(counts) == 21 and min(counts.values()) > 0, 'nonzero probes')
    print('All 21 pair vectors agree across eight real multilinear tests.')


if __name__ == '__main__':
    controls()
    contractions()
