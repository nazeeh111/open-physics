#!/usr/bin/env python3
"""Finite exact checks for Thermal correlations and replica winding."""
from itertools import product
from fractions import Fraction as Q
from math import factorial, prod


def profile():
    for h in range(1, 101):
        a = [Q(h-abs(j), h) for j in range(-h, h+1)]
        assert sum((x-y)**2 for x, y in zip(a, a[1:])) == Q(2, h)
        assert sum(x*x for x in a) == Q(2*h*h+1, 3*h)
    return 100


def gaussian():
    # P(x)=(x1*x2*x3*x4-1)^2/2. At noise variance s the corrected Q
    # replaces each x_i^2 by x_i^2-s. Use shifted moments for E Q and
    # E Q^2, and separately sum the squared Taylor derivatives of P.
    c = (Q(1, 2), Q(-1), Q(1, 2))
    cases = 0
    for center, s in product(((0, 0, 0, 0), (1, 1, 1, 1), (-1, 1, -1, -1),
                              (Q(2, 3), Q(-7, 5), 5, Q(1, 8))),
                             (Q(1), Q(1, 2), Q(2, 19), Q(1, 4096))):
        moments = []
        for y in center:
            m = [Q(1), Q(y)]
            for i in range(2, 5):
                m.append(y*m[-1]+(i-1)*s*m[-2])
            moments.append(m)
        h = ((1,), (0, 1), (-s, 0, 1))

        def mixed(i, j):
            return prod(sum(a*b*m[k+l] for k, a in enumerate(h[i])
                            for l, b in enumerate(h[j])) for m in moments)

        mean = sum(c[i]*mixed(i, 0) for i in range(3))
        second = sum(c[i]*c[j]*mixed(i, j) for i, j in product(range(3), repeat=2))
        plain = sum(c[i]*prod(m[i] for m in moments) for i in range(3))
        assert mean == Q(1, 2)*(prod(center)-1)**2
        assert plain > mean
        variance = Q(0)
        for alpha in product(range(3), repeat=4):
            if sum(alpha) == 0:
                continue
            derivative = sum(c[i]*prod(factorial(i)//factorial(i-k)*y**(i-k)
                                       for y, k in zip(center, alpha))
                             for i in range(max(alpha), 3))
            variance += s**sum(alpha)*derivative**2/prod(map(factorial, alpha))
        assert variance == second-mean*mean > 0
        cases += 1
    return cases


def mul(x, y):
    cols = tuple(zip(*y))
    return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in cols) for row in x)


def power(x, n):
    a = identity(len(x))
    for _ in range(n):
        a = mul(a, x)
    return a


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def trace(x):
    return sum(row[i] for i,row in enumerate(x))


def spectral():
    # A strictly positive kernel with one zero eigenvalue. Compare the
    # centered transfer trace with the unordered energy-difference formula
    # at every lag, including both endpoints and the thermal diagonal.
    domain = range(3)
    basis = ((1, 2, 2), (2, 1, -2), (-2, 2, -1))
    values = (Q(1), Q(1, 3), Q(0))
    assert mul(basis, tuple(zip(*basis))) == ((9, 0, 0), (0, 9, 0), (0, 0, 9))
    kernel = tuple(tuple(sum(values[k]*basis[k][i]*basis[k][j]
                              for k in domain)/9 for j in domain) for i in domain)
    assert min(min(row) for row in kernel) > 0
    powers = [identity(3)]
    for _ in range(24):
        powers.append(mul(kernel, powers[-1]))
    cases = 0
    for r in range(4, 25, 2):
        partition = trace(powers[r])
        mean = sum(i*powers[r][i][i] for i in domain)/partition
        center = tuple(tuple((i-mean)*int(i == j) for j in domain)
                       for i in domain)
        spectral_mass = {Q(0): Q(0), Q(1, 3): Q(0), Q(1): Q(0)}
        for i, j in product(domain, range(2)):
            element = sum(basis[i][k]*(k-mean)*basis[j][k] for k in domain)/9
            q = min(values[i], values[j])/max(values[i], values[j])
            spectral_mass[q] += values[j]**r*element**2/partition
        assert min(spectral_mass.values()) > 0
        series = []
        for lag in range(r+1):
            law = sum(mass*(q**lag+q**(r-lag))/(1+q**r)
                      for q, mass in spectral_mass.items())
            pair = mul(mul(center, powers[lag]), mul(center, powers[r-lag]))
            assert trace(pair)/partition == law > 0
            series.append(law)
            cases += 1
        assert series == series[::-1]
        assert all(b*b <= a*c for a, b, c in zip(series, series[1:], series[2:]))
        assert sum(series[:-1]) == sum(
            mass*(r if q == 1 else (1+q)*(1-q**r)/((1-q)*(1+q**r)))
            for q, mass in spectral_mass.items())
    return cases


def consistent(vertices, constraints):
    # Binary equalities with prescribed differences on an undirected graph.
    links = [[] for _ in range(vertices)]
    for a,b,w in constraints:
        links[a].append((b,w))
        links[b].append((a,w))
    color = [None]*vertices
    for root in range(vertices):
        if color[root] is not None:
            continue
        color[root] = 0
        queue = [root]
        for u in queue:
            for v,diff in links[u]:
                val = color[u] ^ diff
                if color[v] is None:
                    color[v] = val
                    queue.append(v)
                elif color[v] != val:
                    return False
    return True


def arrays(n=3,m=4):
    # Space and time are both periodic. A dual edge is allowed if a primal
    # endpoint is vacant. The dual test counts crossings of a spatial cut.
    def at(i,t):
        return (i % n)+n*(t % m)
    ok = 0
    for mask in range(1 << (n*m)):
        open_edges = []
        dual = []
        for i,t in product(range(n),range(m)):
            a = at(i,t)
            for b,sign,d1,d2,ds in (
                (at(i+1,t),0,at(i,t-1),at(i,t),0),
                (at(i,t+1),int(t==m-1),at(i-1,t),at(i,t),int(i==0))):
                if mask >> a & 1 and mask >> b & 1:
                    open_edges.append((a,b,sign))
                else:
                    dual.append((d1,d2,ds))
        if consistent(n*m,open_edges):
            assert not consistent(n*m,dual)
            assert 4*(n*m-mask.bit_count()) >= n
            ok += 1
    assert 0 < ok < 1 << (n*m)
    return 1 << (n*m), ok


def single_kernel(x,y):
    # Four Z_2 links forming a ring. Spatial gauge averaging leaves one flux.
    return sum(3**(4-(x ^ y ^ g).bit_count()) for g in gauges)


gauges = [sum((v[i]^v[(i+1)%4]) << i for i in range(4))
          for v in product(range(2),repeat=4)]


def block_kernels():
    w = (4,1)
    k = [[single_kernel(x,y) for y in range(2)] for x in range(2)]
    single = tuple(tuple(w[x]*k[x][y] for y in range(2)) for x in range(2))
    out = [[[0]*4 for _ in range(4)] for _ in range(17)]
    for i,j in product(range(4),repeat=2):
        x,z = divmod(i,2)
        y,t = divmod(j,2)
        full = k[x][y]*k[z][t]
        out[16][i][j] = (w[x]*w[z]-1)*full
        # Recompute the 16 clean-column contributions, summing the two
        # independent site-gauge fields before contracting the ring.
        for a,b in product(gauges,repeat=2):
            cols = []
            for e in range(4):
                s = 3 if ((x^y^a) >> e & 1)==0 else 1
                u = 3 if ((z^t^b) >> e & 1)==0 else 1
                cols.append(s*u-1)
            vals = [1]
            for u in cols:
                vals += [u*old for old in vals]
            for mask,val in enumerate(vals):
                out[mask][i][j] += val
        assert sum(c[i][j] for c in out)==single[x][y]*single[z][t]
        for mask in range(15):
            assert out[mask][i][j]==256*3**mask.bit_count()
    return single, k, out


def constraints(j, mask, m):
    eq = []
    for e in range(4):
        if mask!=16 and not (mask >> e & 1):
            continue
        v = 8*j+e
        eq.append((v,8*((j+1)%m)+e,int(j==m-1)))
        eq.append((v,8*j+4+e,0))
        eq.append((v,8*j+4+((e+1)%4),0))
    return eq


def paired(m=3):
    single,k,out = block_kernels()
    same = swapped = 0
    feasible = impossible_equal = different = 0
    first = [constraints(j,mask,m) for j,mask in product(range(m),range(17))]
    # For each active face the four incident edges are also joined via its
    # ring of gauge vertices. For a subset, they meet only at shared vertices.
    exchange = (0,2,1,3)
    for marks in product(range(17),repeat=m):
        eq = []
        a = identity(4)
        for j,mask in enumerate(marks):
            eq.extend(first[17*j+mask])
            a = mul(a,out[mask])
        d = trace(a)
        e = sum(a[i][exchange[i]] for i in range(4))
        same += d
        swapped += e
        if consistent(8*m,eq):
            assert d==e
            feasible += 1
        elif d==e:
            impossible_equal += 1
        else:
            different += 1
    assert same==trace(power(single,m))**2
    assert swapped==trace(power(single,2*m))
    assert swapped < same and min(feasible,impossible_equal,different)>0
    # Single-orientation deletion via the cyclic moment inequality.
    for r in range(3,9):
        z = trace(power(single,r))
        z0 = trace(power(k,r))
        for mask in range(1 << r):
            word = identity(2)
            for j in range(r):
                word=mul(word,k if mask >> j & 1 else single)
            a = mask.bit_count()
            assert trace(word)**r <= z**(r-a)*z0**a
    return feasible, impossible_equal, different


def constants():
    eps = Q(1,65536)
    p = max(Q(1,4096),1-((1-eps)/(1+eps))**2)
    assert 198*p <= Q(1,4)
    # For M>=8, the sum over paths of length at least floor(M/2)
    # has upper bound 1/192, enough for the product lower bound.
    assert (198*p)**4/(1-198*p) <= Q(1,192)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("These checks require Python assertions.")
    print("Temporal profiles", profile())
    print("Gaussian means and variances with negative controls", gaussian())
    print("Spectral trace identities including endpoints", spectral())
    constants()
    print("Paired ring, consistent / accidental equality / different", paired())
    print("Cyclic deletion checks",sum(1 << r for r in range(3,9)))
    print("Occupied arrays / consistent arrays",arrays())
