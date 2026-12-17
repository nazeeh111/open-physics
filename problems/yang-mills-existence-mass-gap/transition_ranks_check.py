#!/usr/bin/env python3
"""Exact controls for the random Fourier probe estimates. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(row) for row in zip(*a)]


def dot(a, b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def mm(a,b):
    bt = tr(b)
    return [[dot(r,c) for c in bt] for r in a]


def sub(a,b):
    return [[x-y for x,y in zip(r,s,strict=True)] for r,s in zip(a,b,strict=True)]


def det(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * v * det([r[:j]+r[j+1:] for r in a[1:]])
               for j,v in enumerate(a[0]) if v)


def gram(rows):
    return mm(rows,tr(rows))


def take(a, ix):
    return [a[i] for i in ix]


def gramdet(rows):
    return det(gram(rows)) if rows else 1


def principal(a, ix):
    return [[a[i][j] for j in ix] for i in ix]


def elem(a, j):
    return sum(det(principal(a,ix)) for ix in combinations(range(len(a)),j))


def exterior():
    """Second moments need only independent mean-zero unit signs.
    The logarithm in the paper requires an additional argument on circles.
    """
    points = list(product((-2,1),(-1,2),(-1,3)))
    rows = [[1,*p] for p in points]
    n = len(points)
    # A rational column mixing does not preserve the original diagonality.
    cols = [[(3 if j==i%5 else 0)+(i*j+2*i-j)%4-2 for j in range(5)]
            for i in range(n)]
    assert any(dot(cols[i],cols[j]) != 0 for i,j in combinations(range(n),2))
    m = 4
    av = [0]*(m+1)
    examples = []
    for z in product((-1,1), repeat=n):
        zd = [[sign*x for x in row] for row,sign in zip(rows,z,strict=True)]
        g = gram(tr(mm(tr(cols),zd)))
        e = [elem(g,j) for j in range(m+1)]
        av = [a+b for a,b in zip(av,e,strict=True)]
        examples.append((e[m],e[m-1]))
    av = [Q(x,2**n) for x in av]
    account = {}
    for j in range(m+1):
        level = {}
        for ix in combinations(range(n),j):
            level[ix] = gramdet(take(cols,ix))*gramdet(take(rows,ix))
        assert av[j] == sum(level.values()) > 0
        account.update(level)
    for j in range(m):
        ext = sum(account[tuple(sorted((*ix,i)))]
                  for ix in combinations(range(n),j) for i in range(n) if i not in ix)
        assert ext == (j+1)*av[j+1]
    assert any(a*av[m-1]>=av[m]*b and a>0 for a,b in examples)
    # Repeating a single random phase is not equivalent to the product law.
    assert min(v[0] for v in examples) < av[m] < max(v[0] for v in examples)
    print("Exterior mean, extension recursion and determinant ratio exact on",
          len(examples),"choices of signs")


def inverse(a):
    n = len(a)
    b = [list(map(Q,r+s)) for r,s in zip(a,eye(n),strict=True)]
    for i in range(n):
        k = next(j for j in range(i,n) if b[j][i])
        b[k],b[i] = b[i],b[k]
        c = b[i][i]
        b[i] = [x/c for x in b[i]]
        for j in range(n):
            if i != j:
                c = b[j][i]
                b[j] = [x-c*y for x,y in zip(b[j],b[i],strict=True)]
    out = [r[n:] for r in b]
    assert mm(a,out)==eye(n)
    return out


def projector(columns):
    b = tr(columns)
    return mm(mm(b,inverse(mm(columns,b))),columns)


def normsq(a):
    return sum(dot(row,row) for row in a)


def graph():
    """One-axis exact model of the two-box construction and its cost."""
    for m in (4,6,8):
        l = m//2
        eps = Q(1,2**(m+7))
        # Use the same dimensions in both boxes and a smaller mass on the second.
        # Work in orthonormal coordinates, with squared weights in the ratio 9:1.
        x = [1+eps*Q(i+1,m) for i in range(m)] + [3+Q(i,m) for i in range(m)]
        polynomial = [[(3 if j<m else 1)*p**k for j,p in enumerate(x)]
                      for k in range(m)]
        divisible = [[(3 if j<m else 1)*(p-1)**l*p**k for j,p in enumerate(x)]
                     for k in range(m-l)]
        a,b = [tr([row[start:start+m] for row in divisible]) for start in (0,m)]
        linear = mm(mm(a,inverse(mm(tr(b),b))),tr(b))
        assert mm(linear,b)==a
        graph_matrix = linear+eye(m)
        retain = sub(eye(2*m),projector(tr(graph_matrix)))
        base = [[int(i==j and i<m) for j in range(2*m)] for i in range(2*m)]
        assert tr(retain)==retain==mm(retain,retain)
        assert normsq(mm(retain,tr(divisible)))==0
        assert normsq(sub(base,retain)) < Q(1,2**(2*m))
        dc = sub(eye(2*m),retain)
        cost = sum((9 if i<m else 1)*dc[i][i] for i in range(2*m))/(10*m)
        assert Q(1,10) < cost < Q(1,8)
        compress = gram(tr(mm(retain,tr(polynomial))))
        assert elem(compress,l)>0 and elem(compress,l+1)==0
    print("Rational graph projections, rank loss and fixed-budget costs exact")


def diagonal(lam,k):
    return [[v**k if i == j else 0 for j in range(len(lam))]
            for i,v in enumerate(lam)]


def periodic():
    """Check both energy signs against a trace and explicit heat weights."""
    lam = [Q(1),Q(3,4),Q(1,3)]
    slab = [[1,2,-1],[3,0,1],[3,-4,-2]]
    w = 3
    for period in (16,21,32):
        norm = sum(v**period for v in lam)
        trans = {(i,j):a**(period-2*w)*slab[j][i]**2/norm
                 for i,a in enumerate(lam) for j in range(len(lam))}
        for lag in range(1,period-2*w):
            r = mm(mm(diagonal(lam,period-2*w-lag),tr(slab)),
                   mm(diagonal(lam,lag),slab))
            trace = sum(r[i][i] for i in range(len(lam)))/norm
            read = sum(z*(lam[j]/lam[i])**lag for (i,j),z in trans.items())
            assert read==trace
            clipped = sum(z*min(Q(1),lam[j]/lam[i])**lag for (i,j),z in trans.items())
            assert clipped < trace
    print("Signed thermal differences agree with all interior trace delays on three periods")


def simplex():
    # Ratio in the dimension choice in the graph example, gamma = 25/24.
    gamma = Q(25,24)
    assert gamma**3*(1-Q(1,8)) < 1
    for n in range(1000,1100):
        m = gamma*n//1
        ell = m//2
        assert comb(m+2,3)-comb(m-ell+2,3)<=comb(n+1,3)
    # Coefficient transform for (1+dY)^k, followed by ((z-1)/d)^k.
    for d in (Q(1,5),Q(2,3),Q(1,100)):
        m = 11
        t = [[comb(k,j)*d**j for k in range(m)] for j in range(m)]
        v = [[comb(k,j)*(-1)**(k-j)/d**k if j<=k else Q(0)
              for k in range(m)] for j in range(m)]
        assert mm(t,v)==eye(m)
        assert all(sum(abs(y) for y in r)==(2/d)**j for j,r in enumerate(tr(v)))
    print("Three-dimensional graph counts and coefficient changes exact")


if __name__=="__main__":
    exterior()
    graph()
    periodic()
    simplex()
