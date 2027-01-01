"""Certify a uniform lower bound on the pair defect in a six-dimensional spin space."""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
import runpy
import sys

ops = runpy.run_path(str(Path(__file__).with_name('solve.py')))


def check(x, label):
    if not x:
        raise ValueError(label)


def inverse_action(gram, form):
    # In a spin-paired frame, (X^t J X)^-1 X^t J E X = (X* X)^-1 X* E X.
    result = []
    for w in zip(*form):
        v, = ops['ker']([list(a)+[b] for a, b in zip(gram, w)], 7)
        check(v[-1] != (0, 0), 'singular Gram matrix')
        z, t = v[-1]
        result.append([(-Q(a*z+b*t, z*z+t*t), Q(a*t-b*z, z*z+t*t)) for a, b in v[:6]])
    return list(zip(*result))


def matrix(rows):
    # Work in independent coordinates, omitting identity after centering.
    idx = ops['basis'](rows)[1]
    h = len(idx)-1
    if h <= 6:
        return h, []
    coordinates = list(ops['coordinates'](rows, idx))[1:]
    V = [v[1:] for v in coordinates]
    mat = ops['product_matrix']
    C = mat(list(zip(*V)), V)
    K = ops['matrix'](rows[0], 6)
    forms = [inverse_action(K, ops['matrix'](rows[i], 6)) for i in idx[1:]]
    trace = [sum(A[j][j][0] for j in range(6)) for A in forms]
    G = []
    for A, t in zip(forms, trace):
        row = []
        for B, s in zip(forms, trace):
            p = [ops['dot'](a, b) for a, b in zip(A, zip(*B))]
            check(sum(b for a, b in p) == 0, 'nonreal trace')
            row.append(sum(a for a, b in p)-t*s/6)
        G.append(row)
    return h, mat(G, C)


def polynomial(M):
    # Characteristic polynomial, highest degree first, after clearing a denominator.
    den = lcm(*(x.denominator for row in M for x in row))
    A = [[int(x*den) for x in row] for row in M]
    n = len(M)
    B = A
    traces = []
    coefficients = [1]
    for j in range(1, n+1):
        traces.insert(0, sum(B[i][i] for i in range(n)))
        c, r = divmod(-sum(u*v for u, v in zip(traces, coefficients)), j)
        check(r == 0, 'Newton division')
        coefficients.append(c)
        if j < n:
            B = ops['product_matrix'](A, B)
    return coefficients, den


def below(p, r, d):
    # Count eigenvalues strictly below r/d. All roots of p are real.
    # Translate p to p(r/d-x), multiplying by d^degree.
    f = [p[0]]
    unit = 1
    for a in p[1:]:
        unit *= d
        f = [r*y-d*x for x, y in zip([0]+f, f+[0])]
        f[0] += unit*a
    signs = [x > 0 for x in f if x]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def roots(p, den, grid=65536):
    # Find lower bounds for the n-6 smallest eigenvalues by exact bisection.
    # Use a positive fallback (1 / trace of the inverse) for very small roots.
    n = len(p)-1
    floor = -Q(p[-1], den*p[-2])
    check(floor > 0 and below(p, 0, 1) == 0, 'expected a positive spectrum')
    cap = 1134*grid+1
    lower = []
    x = 0
    for j in range(n-6):
        a, b = x, cap
        while a+1 < b:
            m = (a+b)//2
            if below(p, m*den, grid) <= j:
                a = m
            else:
                b = m
        x = a
        lower.append(max(Q(x, grid), floor))
    return lower


def rounded(cap, test):
    # Find a positive dyadic lower bound with at least 19 significant bits.
    den = 1
    while not test(Q(2**19, den)):
        den *= 2
    lo, hi = 0, cap*den+1
    while hi-lo > 1:
        m = (hi+lo)//2
        if test(Q(m, den)):
            lo = m
        else:
            hi = m
    return Q(lo, den)


def bounds(lower):
    if not lower:
        return Q(0), Q(0)
    eta = [Q(0)]*(8-len(lower))+lower
    total = sum(eta)
    c = sum(eta[-3:])-eta[0]/3

    def ok(d):
        if 2*d*d <= total-c:
            return True
        a = total-c/4-(2+c/3)*d*d
        return a >= 0 and 3*a*a >= (c*d)**2

    d = rounded(24, ok)
    x = rounded(1, lambda x: 10*x+6*x*x <= d)
    return d, x*x/3


def certificate(data):
    X = ops['spinbasis'](ops['read'](data), ops['theta'])
    check(len(X) == 6, 'this bound needs spin dimension six')
    rank, M = matrix(ops['compress'](X))
    lower = roots(*polynomial(M)) if M else []
    t2 = sum(lower, Q(0))
    d, miss = bounds(lower)
    return {'format': 'tail-2', 'input_sha256': sha256(data).hexdigest(), 'rank': rank,
            'lower_eigenvalues': list(map(str, lower)), 'tail_squared_lower': str(t2),
            'defect_lower': str(d), 'miss_probability_lower': str(miss)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    try:
        record = certificate(sys.stdin.buffer.read() if args.input == '-' else
                             Path(args.input).read_bytes())
        if args.json:
            print(json.dumps(record, sort_keys=True, separators=(',', ':')))
        else:
            print('Rank of traceless pair measurements', record['rank'])
            print('Squared singular-value tail at least', record['tail_squared_lower'])
            print('Every qutrit in this spin closure has root-sum-square pair defect at least',
                  record['defect_lower'])
            print('Any exact code must miss the space with probability at least',
                  record['miss_probability_lower'], 'on the maximally mixed input.')
            if record['defect_lower'] == '0':
                print('This bound is inconclusive. Use solve.py for an exact decision.')
    except (ValueError, OSError, RecursionError, OverflowError) as e:
        parser.error(str(e))
