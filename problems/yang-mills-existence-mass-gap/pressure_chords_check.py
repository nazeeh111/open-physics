"""Rational sign/density brackets and integer four-torus determinant checks."""
from fractions import Fraction as Q
from itertools import product


def log_bounds(x, n=24):
    z = (x-1)/(x+1)
    assert 0 <= z < 1
    s = sum(2*z**(2*j+1)/(2*j+1) for j in range(n))
    return s, s+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def exp_bounds(y, n=29):
    assert 0 < y < 4
    t = Q(1)
    s = t
    for j in range(1, n):
        t = t*y/j
        s += t
    return s, s+t*y/n/(1-y/(n+1))


def chord(x):
    ql, qu = log_bounds(Q(15,13))
    cl, cu = log_bounds(Q(20,13))
    a = x+1
    return (35+64/exp_bounds(a*cu)[1] - 99/exp_bounds(a*ql)[0],
            35+64/exp_bounds(a*cl)[0] - 99/exp_bounds(a*qu)[1])


lo = Q(55417435,10**7)
hi = lo+Q(1,10**7)
assert chord(lo)[1] < 0 < chord(hi)[0]
assert Q(5413458,10**7) < 3/hi < 3/lo < Q(541346,10**6)
q = Q(15,13)
sl, su = Q(0), Q(1)
for _ in range(54):
    s = (sl+su)/2
    if s+s*s+Q(15,1352)*s**3 < Q(35,64):
        sl = s
    else:
        su = s
lower = 3*log_bounds(q)[0]/log_bounds(1/(q*sl))[1]
upper = 3*log_bounds(q)[1]/log_bounds(1/(q*su))[0]
assert Q(541625,10**6) < lower < upper < Q(541635,10**6)


def minor_det(matrix):
    # Fraction-free elimination; the reduced graph Laplacian is positive.
    last = 1
    for k in range(len(matrix)-1):
        p = matrix[k][k]
        assert p > 0
        for i in range(k+1, len(matrix)):
            for j in range(i, len(matrix)):
                x = matrix[i][j]*p - matrix[i][k]*matrix[k][j]
                assert x % last == 0
                matrix[i][j] = matrix[j][i] = x//last
        last = p
    return matrix[-1][-1]


def determinant_test(m, shift):
    vertices = list(product(range(m), range(3), range(3), range(3)))
    idx = {v: i for i, v in enumerate(vertices)}
    lap = [[0]*len(vertices) for _ in vertices]
    for i, v in enumerate(vertices):
        for axis in range(4):
            dest = list(v)
            dest[axis] += 1
            if axis == 0 and dest[0] == m:
                dest[0] = 0
                for j in range(3):
                    dest[j+1] = (dest[j+1] - shift[j]) % 3
            if axis:
                dest[axis] %= 3
            j = idx[tuple(dest)]
            lap[i][i] += 1
            lap[j][j] += 1
            lap[i][j] -= 1
            lap[j][i] -= 1
    total = len(vertices)*minor_det([r[1:] for r in lap[1:]])
    radial = m*m
    for k in product(range(3), repeat=3):
        if not any(k):
            continue
        z = 2+3*sum(1 for x in k if x)
        a, b = 2, z
        for _ in range(1, m):
            a, b = b, z*b-a
        radial *= b - (2 if sum(x*y for x, y in zip(k, shift)) % 3 == 0 else -1)
    assert total == radial
    return total


values = {determinant_test(3, v)
          for v in [(0,0,0), (1,0,0), (1,-1,0), (1,-1,1)]}
assert len(values) == 4
print("Two disjoint rational density brackets and four distinct twisted integer determinants passed.")
