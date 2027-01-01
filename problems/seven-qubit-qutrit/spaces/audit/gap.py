"""Check spectral bounds using symmetric congruences with Pauli data from partial traces."""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import runpy
import sys

calc = runpy.run_path(str(Path(__file__).with_name('verify.py')))
check = calc['check']


def matrices(data):
    X = calc['close'](calc['inputs'](data), calc['spin'])
    check(len(X) == 6, 'six-dimensional space required')
    A = calc['observables'](X)
    labels, x = calc['coordinates'](A, spectral=True)
    check(labels[0] == calc['I'], 'identity coordinate')
    E = [calc['divided'](A[labels[0]], A[e]) for e in labels[1:]]
    n = len(E)
    if n <= 6:
        return n, [], []
    trace, pair = calc['trace'], calc['realtrace']
    H = [[pair(U, V)-Q(trace(U)*trace(V), 6) for V in E] for U in E]
    C = [[sum(v[i+1]*v[j+1] for v in x.values()) for j in range(n)] for i in range(n)]
    # Identity is in x, with zero nonconstant coordinates.
    rows = [row+[Q(i == j) for j in range(n)] for i, row in enumerate(C)]
    for i in range(n):
        check(rows[i][i] > 0, 'positive covariance')
        rows[i] = [z/rows[i][i] for z in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [u-rows[j][i]*v for u, v in zip(rows[j], rows[i])]
    return n, H, [row[n:] for row in rows]


def inertia(matrix):
    # Return negative and zero counts, allowing a completely zero diagonal.
    M = [row[:] for row in matrix]
    minus = 0
    while M:
        n = len(M)
        i = next((j for j in range(n) if M[j][j] != 0), None)
        if i is None:
            t = next(((j, k) for j in range(n) for k in range(j) if M[j][k] != 0), None)
            if t is None:
                return minus, n
            i, j = t
            # Add column j to i, then row j to i. The pivot is twice the off-diagonal.
            for r in M:
                r[i] += r[j]
            M[i] = [x+y for x, y in zip(M[i], M[j])]
        a = M[i][i]
        minus += int(a < 0)
        left = [j for j in range(n) if j != i]
        M = [[M[j][k]-Q(M[j][i]*M[i][k], a) for k in left] for j in left]
    return minus, 0


def number(s):
    check(type(s) is str, 'expected a rational string')
    x = Q(s)
    check(x >= 0 and str(x) == s, 'noncanonical or negative rational')
    return x


def verify(data, record):
    D = json.loads(record, object_pairs_hook=calc['unique'])
    check(type(D) is dict and set(D) == {'format', 'input_sha256', 'rank', 'lower_eigenvalues',
                                         'tail_squared_lower', 'defect_lower', 'miss_probability_lower'}, 'fields')
    check(D['format'] == 'tail-2' and D['input_sha256'] == hashlib.sha256(data).hexdigest(),
          'format or input hash')
    n, H, K = matrices(data)
    check(type(D['rank']) is int and n == D['rank'], 'traceless rank')
    L = D['lower_eigenvalues']
    check(type(L) is list and len(L) == max(n-6, 0), 'wrong number of eigenvalues')
    lower = list(map(number, L))
    check(all(lower) and lower == sorted(lower), 'bounds must be positive in increasing order')
    for j, threshold in enumerate(lower):
        test = [[x-threshold*y for x, y in zip(u, v)] for u, v in zip(H, K)]
        below, _ = inertia(test)
        check(below <= j, 'overstated eigenvalue bound')
    t = number(D['tail_squared_lower'])
    d = number(D['defect_lower'])
    check(sum(lower) == t and (d > 0) == (t > 0), 'tail or sign')
    # Each of the eight smallest eigenvalues has a nonnegative coefficient.
    eta = [Q(0)]*(8-len(lower))+lower
    slope = sum(eta[5:])-eta[0]/3
    remaining = sum(eta)-2*d*d
    if remaining < slope:
        # remaining >= slope*(1/2+d/sqrt(3))^2
        z = 12*remaining-(3+4*d*d)*slope
        check(z >= 0 and z*z >= 48*d*d*slope*slope, 'overstated defect')
    delta = 3*number(D['miss_probability_lower'])
    check((delta > 0) == (d > 0) and delta <= 1 and d >= 6*delta and
          (d-6*delta)**2 >= 100*delta, 'overstated miss probability')
    return D


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input')
    p.add_argument('record', nargs='?', default='-')
    a = p.parse_args()
    try:
        v = verify(Path(a.input).read_bytes(), sys.stdin.buffer.read() if a.record == '-'
                   else Path(a.record).read_bytes())
        print('Verified pair defect bound', v['defect_lower'], 'in the supplied spin closure.')
    except (ValueError, ArithmeticError, OSError, RecursionError, TypeError) as e:
        p.error(str(e))
