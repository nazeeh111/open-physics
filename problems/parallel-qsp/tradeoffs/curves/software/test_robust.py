"""Exact regression checks for the eight-site robust certificate.

Run python3 -BSO test_robust.py. The tests include an independent control
net calculation, exhaustive small dual feasibility checks, and rejected
changes to the problem or certificates. They need only the standard library.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, lcm, prod
from pathlib import Path
import json
import robust as r


HERE = Path(__file__).resolve().parent
RAW = json.loads((HERE/'band.json').read_text())
ROOTS = r.read(RAW)
D = 48
PAIRS = ((-48, 0), (-36, 6), (-24, 9), (0, 12),
         (0, 24), (24, 12), (36, 4), (48, 0))


def check(flag, detail):
    if not flag:
        raise RuntimeError(detail)


def reject(action, expected):
    try:
        action()
    except ArithmeticError as e:
        check(expected in str(e), (expected, str(e)))
        return
    raise RuntimeError(('accepted invalid test', expected))


def basis(n, i):
    return [comb(n, k)*i**k*(n-i)**(n-k) for k in range(n+1)]


def grid(n, m):
    # Grid coordinates (i/n, j/m). Each compactified squared distance
    # is ell/(m*E). Its y derivative is dy/E.
    xscale = lcm(*(comb(n, k) for k in range(n+1)))
    yscale = lcm(*(comb(m, j) for j in range(m+1)))
    for i in range(n+1):
        E = (D*n)**2
        ds = [((2*i-n)*D-n*a)**2+(n*b)**2 for a, b in PAIRS]
        dy = [E-z for z in ds]
        for j in range(m+1):
            ell = [(m-j)*z+j*E for z in ds]
            weight = [u*v for u in basis(m, j) for v in basis(n, i)]
            yield weight, xscale*yscale, ell, dy


def contact_polynomials():
    # The two rectangular grids are unisolvent for bidegrees (8,4)
    # and (16,7). Integer identities include the four edges.
    check(ROOTS == tuple((Q(a,D), Q(b,D)) for a,b in PAIRS), 'root decoding')
    g8, g16 = list(grid(8,4)), list(grid(16,7))
    count = 0
    for J in combinations(range(8), 4):
        K = tuple(j for j in range(8) if j not in J)
        h, d = r.homogeneous(ROOTS, tuple(i+1 for i in J))
        k, e = r.homogeneous(ROOTS, tuple(i+1 for i in K))
        check(d == e == D**8, 'common scale')
        net = [a for row in r.bernstein(h)[0] for a in row]
        slope = [a for row in r.slope_net(h,k) for a in row]
        check((len(net), len(slope)) == (45,136), 'grid sizes')
        for wt, scale, ell, _ in g8:
            value = sum(a*b for a,b in zip(net, wt))
            check(value == scale*prod(ell[i] for i in J), ('product', J))
            count += 1
        for wt, scale, ell, dy in g16:
            # A B_y - B A_y via the signed product rule over all roots.
            direct = sum((1 if i in K else -1)*dy[i]*
                         prod(ell[j] for j in range(8) if i != j)
                         for i in range(8))
            value = sum(a*b for a,b in zip(slope, wt))
            check(value == scale*direct, ('derivative', J))
            count += 1
    print('Independent exact product and derivative evaluations', count)


def restrictions():
    count = 0
    for n in range(17):
        # Coordinate vectors prove both linear restriction formulas.
        for i in range(n+1):
            row = tuple(int(k == i) for k in range(n+1))
            left = tuple(2**(n-k)*comb(k,i) for k in range(n+1))
            right = tuple(2**k*comb(n-k,n-i) for k in range(n+1))
            check(r.halves(row) == (left, right), ('restriction', n, i))
            count += 1
    print('Midpoint restriction basis vectors', count)


def duality():
    count = 0
    for c in product(range(-2,3), repeat=6):
        f, g = c[:3], c[3:]
        slopes = [Q(0)]+[Q(-a,b) for a,b in zip(f,g) if b and a*b<=0]
        expected = min(g)>=0 or any(
            all(a+t*b>=0 for a,b in zip(f,g)) for t in slopes)
        check(r.mixed_nonnegative((f,), (g,)) == expected, ('dual', f, g))
        count += 1
    print('Exact dual feasibility cases', count)


def rejects():
    reject(lambda: json.loads('{"k":2,"k":2}', object_pairs_hook=r.unique),
           'duplicate field')
    reject(lambda: r.read(dict(RAW,k=True)), 'expected the balanced')
    reject(lambda: r.read(dict(RAW,sites=RAW['sites'][:-1])), 'eight roots')
    reject(lambda: r.read(dict(RAW,sites=[[.5,1]]+RAW['sites'][1:])),
           'quoted rationals')
    reject(lambda: r.run(((Q(0), Q(0)),)+ROOTS[1:]), 'peak sample')
    reject(lambda: r.run((ROOTS[1],ROOTS[0])+ROOTS[2:]), 'unresolved rectangle')
    reject(lambda: r.line_bound(ROOTS,r.ALL,0,r.P_LO), 'failed line bound')
    reject(lambda: r.certify(ROOTS,r.BEST,Q(1,100)), 'unresolved rectangle')
    reject(lambda: r.slope_bound(ROOTS,r.BEST,Q(1,100)), 'unresolved ratio')
    reject(lambda: r.unique_contact(ROOTS,r.BEST,
                                    (Q(-1),Q(-1),Q(1,4),Q(1,4))),
           'contact level')
    print('Rejected invalid inputs and false bounds', 10)


if __name__ == '__main__':
    contact_polynomials()
    restrictions()
    duality()
    rejects()
    check(json.dumps(r.run(ROOTS), indent=2)+'\n' == (HERE/'robust.json').read_text(),
          'certificate output differs from robust.json')
    print('Exact certificate replay OK')
