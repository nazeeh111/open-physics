"""Independent deterministic checks for curvature-averages, Sections 2–5.

Inexact inequalities and the continuum spectrum are outside these tests.
"""
from itertools import product, permutations, combinations
from fractions import Fraction
from math import prod
from random import Random


def shift(v, a, dims, sign=1):
    return v[:a] + ((v[a]+sign) % dims[a],) + v[a+1:]


def vertices(dims):
    return product(*(range(n) for n in dims))


def laplace(dims, rng):
    # D phi(v,i) = phi(v) - phi(v+e_i)
    # d A(v,i,j) = A(v,i)+A(v+e_i,j)-A(v+e_j,i)-A(v,j)
    count = wrong = 0
    I = range(len(dims))
    A = {(x, i): rng.randrange(-19, 20) for x in vertices(dims) for i in I}
    add = lambda x, i: shift(x, i, dims)
    sub = lambda x, i: shift(x, i, dims, -1)
    div = {x: sum(A[x, i]-A[sub(x, i), i] for i in I) for x in vertices(dims)}
    curl = {(x, i, j): A[x, i]+A[add(x,i), j]-A[add(x,j), i]-A[x, j]
            for x in vertices(dims) for i in I for j in I}
    for x in vertices(dims):
        for i in I:
            q = sum(curl[x, i, j]-curl[sub(x,j), i, j] for j in I)
            qc = sum(curl[x, i, j]-curl[add(x,j), i, j] for j in I)
            DD = div[x]-div[add(x,i)]
            target = sum(2*A[x,i]-A[add(x,j),i]-A[sub(x,j),i] for j in I)
            assert target == q + DD
            count += 1
            wrong += target != qc + DD
    assert wrong > count//2
    return count, wrong


def check_neighbors(dims):
    # Only tree edges and a single wrap link per direction may be given.
    I = range(len(dims))
    tree = {(x,i) for x in vertices(dims) for i in I
            if x[i]+1 < dims[i] and not any(x[i+1:])}
    assert len(tree) == prod(dims)-1
    done = set(tree)
    anchors = 0
    for wrapping in (False, True):
        for i in reversed(I):
            sort = lambda x: sum(x)-x[i] if wrapping else sum(x[i+1:])
            for x in sorted(vertices(dims), key=sort):
                if (x[i]+1 == dims[i]) != wrapping or (x,i) in done:
                    continue
                earlier = [j for j in I if j != i and x[j] and (wrapping or j > i)]
                if not earlier:
                    assert wrapping and sum(x) == dims[i]-1
                    anchors += 1
                else:
                    j = earlier[-1]
                    y = shift(x, j, dims, -1)
                    assert {(y,i), (y,j), (shift(y,i,dims),j)} <= done
                done.add((x,i))
    assert len(done) == len(dims)*prod(dims)
    assert anchors == len(dims)
    return len(done)


def gauge_product():
    # Noncommutative finite analogue of the Haar elimination.
    group = tuple(permutations(range(3)))
    mul = lambda p,q: tuple(p[k] for k in q)
    inv = lambda p: tuple(p.index(k) for k in range(3))
    seen = {}
    cycle = set()
    tree = [(2,1), (0,1), (2,3), (4,3)]
    for v in product(group, repeat=5):
        labels = tuple(mul(inv(v[i]),v[j]) for i,j in tree)
        seen[labels] = 1 + seen.get(labels, 0)
        cycle.add(labels + (mul(inv(v[0]),v[4]),))
    assert len(seen) == len(group)**4
    assert set(seen.values()) == {len(group)}
    assert len(cycle) == len(seen) < len(group)**5
    values = {g: Fraction(i+1,21) for i,g in enumerate(group)}
    expectation = sum(c*prod(values[g] for g in labels)
                      for labels,c in seen.items())/len(group)**5
    assert expectation == Fraction(1, len(group))**4
    return len(seen), len(group)**5


def divisors(dims):
    # Growth comparisons for a radial coefficient and a relative center
    # score with one standardized observation per face.
    beta, exponent = dims
    L = beta
    # powers of exp(L), L in the asymptotic bound m=exp(L/3) L^-6
    def scale(m, delta=0, b=0, log=0):
        return (Fraction(m,3)-Fraction(delta,2)-Fraction(b,3),
                -6*m+6*delta+3*b+log)
    assert scale(1,0,1)==(0,-3)     # m b
    assert scale(3,2,0,6)==(0,0)    # m^3 delta^2 L^6
    assert scale(-3,0,0,2)==(-1,20)
    N = beta**exponent
    # Dimension factor on an internal face kills the sum over its links.
    assert sum(Fraction(1,N*N) for _ in range(N)) == Fraction(1,N)
    return N


if __name__ == "__main__":
    rng = Random(111)
    ls = [laplace(d, rng) for d in ((3,3,3,3),(2,3,4,5),(4,5,6,7))]
    print("incidence entries, wrong-shift failures", tuple(map(sum,zip(*ls))))
    sizes = list(product(range(2,6),repeat=4))
    print("grids, distinct link labels",len(sizes),sum(map(check_neighbors,sizes)))
    print("tree choices and configurations",gauge_product())
    print("center score arithmetic",sum(divisors((j,3)) for j in range(2,11)))
