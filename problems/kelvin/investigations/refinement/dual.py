"""Rational lower bound for free fillings of the graded junction curves.

The upper certificate separately checks admissibility. Only the projected
coordinates of its controls and the outer edge curves are used here.
"""
from functools import cache
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'proofs'))
import curved as c

D = 2*10**10
P = 3324040126
# Index of the fan, axis a, lower and upper x, lower and upper y in hundredths.
SPECS = ((0, (0, 0, 1), (-42, 42, -100, 67)),
         (5, (1, 1, 0), (-51, 51, -115, 115)),
         (3, (0, 1, 0), (-51, 51, -74, 74)))


def plus(*terms):
    result = {}
    for factor, poly in terms:
        for key, value in poly.items():
            result[key] = result.get(key, 0) + factor * value
    return {k: v for k, v in result.items() if v}


def times(p, q):
    result = {}
    for (i, j), u in p.items():
        for (k, l), v in q.items():
            key = (i+k, j+l)
            result[key] = result.get(key, 0) + u*v
    return {k: v for k, v in result.items() if v}


def diff(poly, axis):
    return {(i-1, j) if axis == 0 else (i, j-1): (i, j)[axis]*u
            for (i, j), u in poly.items() if (i, j)[axis]}


def bernstein(poly, rectangle, denominator):
    # Tensor Bernstein enclosure after substituting (low + (high-low)t)/100.
    degree = max([0] + [max(key) for key in poly])
    @cache
    def basis(i, k, low, high):
        return sum(F(comb(i, h)*comb(k, h)*low**(i-h)*(high-low)**h,
                     comb(degree, h)*100**i) for h in range(min(k, i)+1))
    x0, x1, y0, y1 = rectangle
    col = {}
    for (i, j), v in poly.items():
        for k in range(degree+1):
            col[k, j] = col.get((k, j), 0) + v*basis(i, k, x0, x1)
    vals = [sum((col.get((k, j), 0)*basis(j, l, y0, y1)
                 for j in range(degree+1)), F()) / denominator
            for k in range(degree+1) for l in range(degree+1)]
    return min(vals), max(vals)


def fields(f, N, a, rect):
    b = c.cross(N, a)
    A, B, L = c.dot(a, a), c.dot(b, b), c.dot(N, N)
    assert c.dot(N, a) == 0 and B == L*A
    # D times the polynomial stream function. Mixed partials cancel.
    psi = {(i, j): 2*v for i, j, v in json.loads((HERE/'streams.json').read_text())[str(f)]}
    p = P if f == 0 else 0
    U = plus((1, diff(psi, 1)), (p//2, {(1, 0): 1}))
    V = plus((-1, diff(psi, 0)), (p//2, {(0, 1): 1}))
    assert plus((1, diff(U, 0)), (1, diff(V, 1))) == ({(0, 0): p} if p else {})
    S = plus((L, times(U, U)), (1, times(V, V)))
    Q = B*D**2
    smax = bernstein(S, rect, Q)[1]
    print('face', f, 'upper bound on squared tangential component in millionths',
          -(-smax*10**6//1), flush=True)
    assert 16*smax <= 1

    # h(s) bounds sqrt(1-s) from below on 0 <= s <= 1/16.
    # Replace s^4 by s^4+s(R-s)(s-u)^2 and bound the series tail.
    R, u, K = F(1, 16), F(1, 80), F(3, 64)
    h = [F(1), -F(1, 2)-K*R*u*u,
         -F(1, 8)+K*(2*R*u+u*u), -F(1, 16)-K*(R+2*u)]
    # Check nonnegative Bernstein coefficients of h and 1-s-h^2 as well.
    H = {(i, 0): v for i, v in enumerate(h)}
    test = plus((1, {(0, 0): 1, (1, 0): -1}), (-1, times(H, H)))
    for poly in [H, test]:
        tpoly = {(i, j): v*R**i for (i, j), v in poly.items()}
        for low in range(0, 100, 10):
            assert bernstein(tpoly, (low, low+10, 0, 100), 1)[0] >= 0
    T = {}
    power = {(0, 0): 1}
    for i, coefficient in enumerate(h):
        T = plus((1, T), (coefficient / Q**i, power))
        if i+1 < len(h):
            power = times(power, S)
    alpha = F(isqrt(10**32 // L), 10**16)
    assert 0 < L*alpha**2 <= 1
    W = {(i+1, j): t*alpha/(A*(i+1)) for (i, j), t in T.items()}
    return U, V, W


def geometry(p, n, q, entries):
    skeleton = c.skeleton()
    unused = {z[:2] for z in skeleton}
    for f, a, rect in SPECS:
        tag = entries[f][0]
        x, N = tag[:2]
        b = c.cross(N, a)
        orbit = {c.move(g, tag)[:2] for g in c.GROUP}
        orbit |= {c.reverse(c.move(g, tag))[:2] for g in c.GROUP}
        assert orbit <= unused and len(orbit) == (12 if f == 3 else 48)
        unused -= orbit
        # Pick one full face, respecting both endpoint and side reversals.
        face = {}
        for z, _, coeff in entries:
            for g in c.GROUP:
                moved = c.move(g, z)
                for rev, t in enumerate([moved, c.reverse(moved)]):
                    if t[:2] != (x, N):
                        continue
                    flip = (c.sign(*g[:2]) < 0) != bool(rev)
                    vals = {((k[0], k[2], k[1]) if flip else k):
                            tuple(r + rev*s*(q//2) for r, s in zip(c.ortho(g, v), N))
                            for k, v in coeff.items()}
                    assert face.setdefault(t, vals) == vals
        assert set(face) == {z for z in skeleton if z[:2] == (x, N)}
        edges = []
        for coeff in face.values():
            for value in coeff.values():
                for axis, low, high in ((a, *rect[:2]), (b, *rect[2:])):
                    # The sole volume adjustment is parallel to N.
                    assert low*q < 100*c.dot(value, axis) < high*q
            for i in range(n):
                edges.append([coeff[0, p*n-p*i-j, p*i+j] for j in range(p+1)])
        assert sorted(e[0] for e in edges) == sorted(e[-1] for e in edges)
        yield f, N, a, rect, len(orbit)//2, edges
    assert not unused


@cache
def exact_rule(m):
    # Integrate degree <= m by exact interpolation on 0,1/m,...,1.
    # All signs and all cancellations are evaluated with integers.
    product = [1]
    for i in range(m+1):
        product = [x-i*y for x, y in zip([0]+product, product+[0])]
    scale = lcm(*range(1, m+2))
    moments = [m**k*(scale//(k+1)) for k in range(m+1)]
    weights = []
    for i in range(m+1):
        quotient = [1]
        for u in product[-2:0:-1]:
            quotient.append(u+i*quotient[-1])
        assert product[0] == -i*quotient[-1]
        weights.append((-1)**(m-i)*comb(m, i)*c.dot(moments, quotient[::-1]))
    den = scale*factorial(m)
    powers = [1]*(m+1)
    for j in range(m+1):
        assert (j+1)*c.dot(powers, weights) == den*m**j
        powers = [i*v for i, v in enumerate(powers)]
    return weights, den


def homogeneous(poly, scale, degree):
    # Horner's rule on nonzero exponents only.
    rows = {}
    for (i, j), u in poly.items():
        assert i+j <= degree and type(u) is int
        rows.setdefault(j, {})[i] = u*scale**(degree-i-j)
    def gaps(row):
        old = max(row, default=0)
        pairs = []
        for k in sorted(row, reverse=True):
            pairs.append((old-k, row[k]))
            old = k
        return pairs, old
    groups, final = gaps({j: gaps(row) for j, row in rows.items()})
    def evaluate(x, y):
        val = 0
        for dy, (row, last) in groups:
            term = 0
            for dx, coeff in row:
                term = term*x**dx + coeff
            val = val*y**dy + term*x**last
        return val*y**final
    return evaluate


def curves(p, m):
    for i in range(m+1):
        B = [comb(p, j)*i**j*(m-i)**(p-j) for j in range(p+1)]
        d = [p*m*comb(p-1, j)*i**j*(m-i)**(p-1-j) for j in range(p)]
        yield B, [u-v for u, v in zip([0]+d, d+[0])]


def integral(p, q, N, a, edges, U, V, W, pressure):
    b = c.cross(N, a)
    B = c.dot(b, b)
    # omega = z [(V-py/3) dx + (px/3-U) dy]/B + W dy.
    C = plus((3, V), (-pressure, {(0, 1): 1}))
    E = plus((-3, U), (pressure, {(1, 0): 1}))
    d = max([0]+[sum(k) for k in (*C, *E)])
    e = max(sum(k) for k in W)
    m = p*max(d+2, e+1)-1
    scale = q*m**p
    w, den = exact_rule(m)
    rules = list(curves(p, m))
    r = lcm(*(v.denominator for v in W.values()))
    h = homogeneous({k: int(v*r) for k, v in W.items()}, scale, e)
    u = homogeneous(C, scale, d)
    v = homogeneous(E, scale, d)
    t1 = t2 = 0
    for edge in edges:
        X, Y, Z = [[c.dot(P, axis) for P in edge] for axis in (a, b, N)]
        for weight, (K, G) in zip(w, rules, strict=True):
            x, y, z = c.dot(K, X), c.dot(K, Y), c.dot(K, Z)
            dx, dy = c.dot(G, X), c.dot(G, Y)
            t1 += weight*z*(u(x, y)*dx + v(x, y)*dy)
            t2 += weight*h(x, y)*dy
    return (F(t1, den*3*B*D*scale**(d+2)) +
            F(t2, den*r*scale**(e+1)))


def main():
    if not __debug__:
        raise SystemExit('Enable assertions')
    p, n, q, entries = c.build(HERE/'graded66.json')
    lower = F(2*P, D)
    for f, N, a, rect, count, edges in geometry(p, n, q, entries):
        U, V, W = fields(f, N, a, rect)
        value = integral(p, q, N, a, edges, U, V, W, P if f == 0 else 0)
        print('face', f, 'count', count, 'flux less pressure term, floored at 10^-15',
              value*10**15//1, flush=True)
        lower += count*value
        if f == 0:
            assert 0 < 12*value + F(P, D) < 6
    print('fixed trace mean full area lower bound x 10^15', lower*10**15//4, flush=True)
    assert lower/4 > F(52883389, 10**7)


if __name__ == '__main__':
    main()
