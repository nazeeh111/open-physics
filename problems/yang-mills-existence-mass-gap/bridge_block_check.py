"""Exact finite controls for the transfer, angular projection and blocking lemmas."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def mm(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(a,b)) for b in zip(*B)) for a in A)


def power(A,n):
    B = tuple(tuple(int(i == j) for i in range(len(A))) for j in range(len(A)))
    for _ in range(n):
        B = mm(B,A)
    return B


def factorization():
    count = missing = 0
    for s,t,u in ((2,1,3), (3,2,4), (6,3,5), (1,3,8)):
        # Gram construction ensures a strictly positive PSD transfer.
        P = ((s,t),(1,u))
        K = mm(P, tuple(zip(*P)))
        for L,n in ((2,6),(3,8),(4,10),(5,12)):
            E = {h: power(K,h) for h in range(n+1)}
            for x,y in product(range(2),repeat=2):
                def hit(z,j):
                    return K[z][1] if j == 1 else K[z][0]*K[0][0]**(j-2)*K[0][1]
                split = sum(hit(x,i)*E[n-i-j][1][1]*hit(y,j)
                            for i,j in product(range(1,L),repeat=2))
                paths = accepted = omitted = 0
                for inside in product(range(2), repeat=n-1):
                    v = (x,)+inside+(y,)
                    wt = prod(K[a][b] for a,b in zip(v,v[1:]))
                    paths += wt
                    if any(v[1:L]) and any(v[-L:-1]):
                        accepted += wt
                    if v[L-1] and v[n-L+1]:
                        omitted += wt
                assert paths == E[n][x][y]
                assert split == accepted
                missing += omitted != accepted
                count += 1
    return count, missing


def score_projection():
    count = cross = 0
    for n in range(2,8):
        states = list(product((0,1),repeat=n))
        w = [prod(2+i+x for i,x in enumerate(a)) for a in states]
        z = sum(w)
        def E(f):
            return Q(sum(a*b for a,b in zip(f,w)),z)
        for r in range(1,10):
            F = [(sum((j+2)*x for j,x in enumerate(a))+r)**2*(2*a[0]-1)
                 + prod((2*x-1) for x in a) for a in states]
            bar = E(F)
            centered = [v-bar for v in F]
            ps = []
            for i in range(n):
                rows = []
                for x in range(2):
                    col = [int(a[i] == x) for a in states]
                    rows.append(E([a*b for a,b in zip(centered,col)])/E(col))
                p = [rows[a[i]] for a in states]
                assert E(p) == 0
                ps.append(p)
            pair = lambda f,g: E([a*b for a,b in zip(f,g)])
            for i,j in product(range(n),repeat=2):
                assert pair(ps[i],ps[j]) == (pair(ps[i],centered) if i == j else 0)
            assert sum(pair(f,f) for f in ps) <= pair(centered,centered)
            # Summing all noncentered projections instead overcounts the constant.
            bad = sum(pair(f,f)+bar*bar for f in ps)
            cross += bad > pair(F,F)
            count += 1
    return count, cross


def column_support():
    # A single vertex acts on a full column. A tensor product projection
    # discards a component whenever any of its active factors is removed.
    count = simultaneous = 0
    for n in range(1,9):
        for labels in product((0,1,2),repeat=n):
            if not any(labels):
                continue
            killed = sum(int(any(v == i for v in labels)) for i in (1,2))
            assert killed >= 1
            simultaneous += killed < sum(v != 0 for v in labels)
            count += 1
    return count, simultaneous


def radial():
    count = 0
    for R in range(1,55):
        for s in range(max(1,R-2),R+1):
            costs = []
            for j in range(R+1):
                left = max(0,1-Q(j,s))
                right = max(0,1-Q(j,R))
                assert abs(left-right) <= Q(R-s,R)
                if j:
                    costs.append((left-prev)**2)
                prev = left
                count += 1
            assert sum(costs) == Q(1,s)
    return count


if __name__ == "__main__":
    print("first-hit factorizations, forced fixed-time losses:", *factorization())
    print("orthogonal decompositions, failures without centering:", *score_projection())
    print("column supports, failures of summing factor bounds:", *column_support())
    print("radial coefficients:", radial())
