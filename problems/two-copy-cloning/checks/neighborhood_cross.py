#!/usr/bin/env python3
"""Independent verification in the original four coordinates.

Realize each direction between two copies of the left flag. Compute
the second Taylor coefficient directly and polarize. Interpolation
uses five points inside the parameter interval. All tests are exact.
"""

from fractions import Fraction as Q
from math import isqrt, lcm


def require(test):
    if not test:
        raise ValueError("independent certificate check failed")


def pair(a, b):
    return sum(i*j for i, j in zip(a, b, strict=True))


def add(a, b):
    return [x+y for x, y in zip(a, b, strict=True)]


def scale(x, a):
    return [x*i for i in a]


def product(a, b):
    return [i*j for i in a for j in b]


def mat(a, b):
    cols = [b[i::4] for i in range(4)]
    return [v*q+w*r+x*s+y*t for v, w, x, y in
            (a[i:i+4] for i in range(0, 16, 4)) for q, r, s, t in cols]


def transpose(a):
    return [x for k in range(4) for x in a[k::4]]


# Twice the unit directions, with an extra sqrt(2) on the weak rows.
R = ((2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, -2),
     (1, 1, -1, 1), (1, 1, 1, -1), (2, -2, 0, 0))
M = (1, 1, 2, 1, 1, 2)
C = (0, 1, 0, 2, 3, 2)
D = (R[0], R[1], R[3], R[4])
G = ((0, 1), (1, 0), (1, 2), (2, 1),
     (3, 4), (4, 3), (4, 5), (5, 4))


def contractions(a, d):
    left = [pair(d, a[i::4]) for i in range(4)]
    right = [pair(d, a[i:i+4]) for i in range(0, 16, 4)]
    return left + right


def pairing(z, w, u, v):
    # The bilinear cost times 16 v^2. Unit readout vectors are d/2.
    s = sum(pair(a, b) for a, b in zip(z, w))
    r = pair(add(*z[:2]), add(*w[2:])) + pair(add(*z[2:]), add(*w[:2]))
    g = sum(pair(contractions(a, d), contractions(b, d))
            for a, b, d in zip(z, w, D))
    return 16*v*v*s - 16*u*v*r - (2*v*v-u*v-u*u)*g


def value(h, t):
    u, v = t.numerator, t.denominator
    x = [v, v, u, v, v, u]
    y = [(*h[j:j+2], h[j+2], -h[j+2]) for j in range(8, 26, 3)]
    act = dict(zip(G, h[:8], strict=True))
    a = [[0]*16 for _ in range(4)]
    c = [[0]*16 for _ in range(4)]
    rotation = [[0]*16 for _ in range(2)]
    norm = 0
    for i in range(6):
        # 4v times the base and the row increment.
        k = C[i]
        a[k] = add(a[k], [s*x[i]//M[i] for s in product(R[i], R[i])])
        c[k] = add(c[k], scale(2*v, product(R[i], y[i])))
        norm += M[i]*pair(y[i], y[i])
    for (i, j), z in act.items():
        rotation[i//3] = add(rotation[i//3], scale(z, product(R[i], R[j])))
        norm += M[i]*M[j]*z*z

    # For each list let the generator have blocks (0,-B^T; B,0),
    # where rotation = 4B. At orders zero, one, two the nonzero flag
    # alternates. These three coefficients carry the same factor 128v.
    base = [scale(32, b) for b in a]
    first, second = [], []
    for i in range(4):
        p = rotation[i//2]
        q = mat(p, a[i])
        first.append(add(scale(8, q), scale(32, c[i])))
        second.append(mat(scale(-1, transpose(p)), add(q, scale(8, c[i]))))
    n = pairing(first, first, u, v) + 2*pairing(base, second, u, v)
    out = Q(n, (128*v)**2*16*v*v)
    out -= Q(norm, 1000)
    out += Q(sum(x[i]*pair(y[i], R[i]) for i in range(6)), 2*v)**2
    out += t*(1-t)*(pair(y[0], y[1])+pair(y[3], y[4]))

    # Entries of the linear correction with their signs in each list.
    def term(a, b, i, j, num, den, radical):
        z = M[a]*M[b]*M[i]*M[j]*radical
        require(isqrt(z)**2 == z)
        return Q(num*isqrt(z), den*v)*(
            Q(act[a, b]*x[j]*pair(y[i], R[j]), M[j])
            - Q(act[b, a]*x[i]*pair(y[j], R[i]), M[i]))

    for a, b, i, j, k in ((0, 1, 4, 5, -1), (3, 4, 1, 2, 1)):
        out += term(a, b, i, j, k, 24, 2)
        out += term(a, b, j, i, k, 24, 2)
    for a, b, i, j, k in ((1, 2, 3, 4, -1), (4, 5, 0, 1, 1)):
        out += term(a, b, i, j, k, 32, 2)
        out -= term(a, b, j, i, k, 32, 2)
        out += term(a, b, a, b, -3, 8, 1)
    return out

def coefficients(h):
    l, r = Q(3, 8), Q(39, 100)
    p = value(h, l)
    q = value(h, r)
    m = 16*value(h, (l+r)/2)-p-q
    b = 81*value(h, (2*l+r)/3)-16*p-q-4*m
    c = 81*value(h, (l+2*r)/3)-p-16*q-4*m
    a1, a3 = (2*b+c)/24, (2*c+b)/24
    a2 = (m-4*(a1+a3))/6
    return p, a1, a2, a3, q


def positive(h):
    # Complete squares, starting with the last variable. Divide all
    # remaining coefficients by their common factor at each step.
    from math import gcd
    den = lcm(*(a.denominator for row in h for a in row))
    m = [[int(a*den) for a in row] for row in h]
    while m:
        row, m = m[-1], m[:-1]
        require(row[-1] > 0)
        q = [[row[-1]*x-a[-1]*b for x, b in zip(a[:-1], row[:-1])]
             for a in m]
        g = gcd(*(a for r in q for a in r))
        m = [[a//g for a in r] for r in q]


def main():
    unit = [[int(i == j) for j in range(26)] for i in range(26)]
    m = [[[Q(0)]*26 for _ in range(26)] for _ in range(5)]
    for i, u in enumerate(unit):
        for h, a in zip(m, coefficients(u), strict=True):
            h[i][i] = a
        for j in range(i):
            for h, a in zip(m, coefficients(add(u, unit[j])), strict=True):
                h[i][j] = h[j][i] = (a-h[i][i]-h[j][j])/2
    # An extra evaluation off the interpolation grid checks the signs,
    # all cross terms and the degree.
    for v in (list(range(-13, 13)), [(-1)**i*(i+1) for i in range(26)]):
        h = sum(c*pair(v, [pair(row, v) for row in b])
                for c, b in zip((1, 12, 54, 108, 81), m))
        require(h == 256*value(v, (Q(3, 8)+3*Q(39, 100))/4))
    for i, h in enumerate(m):
        positive(h)
        print("Bernstein coefficient", i, "positive on all 26 variables")
    print("Two-flag Taylor check and reverse elimination passed.")


if __name__ == "__main__":
    main()
