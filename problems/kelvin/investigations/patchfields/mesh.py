"""Shared geometry for the piecewise linear test fields, with exact moments."""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'proofs'))
import curved as c

ZERO = (0, 0, 0)
UNIT = 10**9
GRADE = ROOT / 'investigations/refinement/graded66.json'


def label_list(z):
    _, direction, left, right = z
    a, b = set(left), set(right)
    common, = a & b - {ZERO, direction}
    i, = a - b
    j, = b - a
    return ZERO, direction, common, i, j


def get_data():
    p, n, den, original = c.build(GRADE)
    assert p == n == 6 and den == 10**13
    data, shift = c.fix(p, n, den, original)
    assert shift == F(-2241748043000649842315946112171, 4157550941451477476747942559810000000000000)
    # Only the first small patch uses the additional volume correction.
    for (z, m, controls, q), (tag, mult, raw) in zip(data, original, strict=True):
        assert (z, m) == (tag, mult)
        assert all(tuple(v * (q//den) for v in raw[k]) == w
                   for k, w in controls.items() if k != (34, 1, 1))
    return data


@cache
def nodes(n):
    return [(u, v) for _, u, v in c.exps(n)]


@cache
def index(n):
    return {pt:i for i, pt in enumerate(nodes(n))}


@cache
def patches():
    out = []
    for grid in c.split(6, 6):
        _, a, b = grid[0]
        sign = (grid[-1][1]-a)//6
        assert a%6 == b%6 == 0 and abs(sign) == 1
        assert grid == [(36-i-j, i, j) for u,v in nodes(6)
                        for i,j in [(a+sign*u, b+sign*v)]]
        out.append((a//6, b//6, sign, grid))
    return out


@cache
def charts(n):
    ids = index(6*n)
    result = []
    for x,y,sign,grid in patches():
        result.append([ids[x*n+sign*u,y*n+sign*v] for u,v in nodes(n)])
    return result


@cache
def cells(n):
    """The affine chart on a small triangle has derivative sign/n times I."""
    ids = index(n)
    triangles = []
    for u,v in nodes(n-1):
        triangles.append((ids[u,v], ids[u+1,v], ids[u,v+1], 1))
        if u+v+2 <= n:
            triangles.append((ids[u+1,v+1], ids[u,v+1], ids[u+1,v], -1))
    assert len(triangles) == n*n
    return triangles


def outer(n):
    return [(a, b) for a,b in nodes(n) if a*b == 0 or a+b == n]


def seam(z, g, n, u, v):
    """A node of a common edge in the lifted cellulation, modulo the periods.

    Corners use four names. A spoke in a face uses two names and an
    endpoint. An interior point of a triple arc uses three names, both
    endpoints and the position counted from the first in sorted order.
    Return all five site names in the same coordinates, in input order.
    """
    x = c.move(g, z)[0]
    raw = [tuple(i+j for i,j in zip(x, c.ortho(g, r))) for r in label_list(z)]
    size = (4 if u*v == 0 else 3) if u+v == n else 2
    active = raw[:min(size,3)] + ([raw[3 if v == 0 else 4]] if size == 4 else [])
    shift = tuple(4*(i//4) for i in min(active))
    sites = tuple(c.sub(k, shift) for k in raw)
    active = tuple(sorted(c.sub(k,shift) for k in active))
    if size == 4 or u+v == 0:
        key = active, (), 0
    elif size == 3:
        key = active, tuple(sorted(sites[3:])), (v if sites[3] < sites[4] else u)
    else:
        assert u*v == 0
        key = active, tuple(sorted((sites[2],sites[3 if v == 0 else 4]))), u+v
    return key, sites


def power_coefficients(poly, degree):
    """Homogeneous barycentrics to ordinary powers of x,y."""
    out = [0]*len(nodes(degree))
    idx = index(degree)
    for (a,b,h) in c.exps(degree):
        z = poly.get(c.idx((a,b,h)), 0)
        for k,i,j in c.exps(a):
            out[idx[b+i,h+j]] += (-1)**(i+j)*c.multi((k,i,j))*z
    return out


@cache
def stencil(n):
    """Integrals of local nodal functions times x^a y^b.

    The common denominator is 13! n^12. At pass degree 10, the three
    weights multiply the barycentric coordinates 1-x-y, x and y.
    """
    w = [[0]*len(nodes(10)) for _ in nodes(n)]
    for p,q,r,s in cells(n):
        u,v = nodes(n)[p]
        for d,(a,b) in enumerate(nodes(10)):
            A = B = C = 0
            for i in range(a+1):
                f = comb(a,i) * u**(a-i) * factorial(i)
                for j in range(b+1):
                    t = (f*comb(b,j)*v**(b-j)*factorial(j)*s**(i+j)
                         * (factorial(13)//factorial(i+j+3)))
                    A += t
                    B += t*(i+1)
                    C += t*(j+1)
            m = n**(10-a-b)
            w[p][d] += m*A
            w[q][d] += m*B
            w[r][d] += m*C
    den = factorial(13)*n**12
    for k,(a,b) in enumerate(nodes(10)):
        assert sum(x[k] for x in w)*factorial(a+b+2) == den*factorial(a)*factorial(b)
    return w, den


def patch_geometry(entry, part):
    z, m, raw, q = entry
    grid = patches()[part][-1]
    controls = [raw[k] for k in grid]
    if part != 0:
        h = q//10**13
        assert all(all(v%h == 0 for v in a) for a in controls)
        controls = [tuple(v//h for v in a) for a in controls]
        q //= h
    X, J = c.geom(6, controls)
    return q, controls, X, J

