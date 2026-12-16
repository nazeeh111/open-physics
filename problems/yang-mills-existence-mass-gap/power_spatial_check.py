"""Exact finite tests for the two pressure reviews. Python 3.9+, stdlib."""
from fractions import Fraction as F
from itertools import product
from math import isqrt

def dot(x, y):
    return sum(a * b for a, b in zip(x, y))

def ix(A):
    return list(zip(*A))

def mul(A, B):
    return [[dot(x, y) for y in ix(B)] for x in A]

def dif(A, B):
    return [[a - b for a, b in zip(x, y)] for x, y in zip(A, B)]

def outer(x, y, m):
    return [[m * a * b for b in y] for a in x]

def diag(d):
    return [[a * (i == j) for j in range(len(d))] for i, a in enumerate(d)]

def inverse2(A):
    (a, b), (c, d) = A
    return [[v / (a*d-b*c) for v in row] for row in ((d, -b), (-c, a))]

def check_resolvents():
    checks = rejects = 0
    for k, z, u, v in product(range(1, 10), (0, F(1,9), 1, 13), (-2, -1, 1, 3), (-3, -2, 0, 1)):
        a = [F(1, k*k) + z, F(1, 2) + z, F(1) + z]
        b = [1/x for x in a]
        n = [F(1), F(u), F(v)]
        B = [[-u, -v], [1, 0], [0, 1]]
        R = mul(mul(B, inverse2(mul(mul(ix(B), diag(a)), B))), ix(B))
        h = [x*y for x, y in zip(n, b)]
        # Full inverse minus the lifted compressed inverse is positive.
        assert dif(diag(b), R) == outer(h, h, 1 / dot(n, h))
        # Two-sided compression of the full inverse can enlarge a diagonal.
        P = dif(diag([1]*3), outer(n, n, 1 / dot(n, n)))
        Q = mul(mul(P, diag(b)), P)
        rejects += any(Q[i][i] > b[i] for i in range(3))
        checks += 1
    assert rejects > 0
    return checks, rejects

def add(*q):
    return tuple(map(sum, zip(*q)))

def scale(a, q):
    return tuple(a*x for x in q)

def qm(p, q):
    a,b,c,d = p
    w,x,y,z = q
    return (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
            a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)

def check_repeated():
    I, X, Z, W = map(tuple, diag([1]*4))
    assert qm(X,Z) == W
    singles = corrections = 0
    for k in range(3, 19):
        t = F(1, 2**k)
        P = ((1-t*t)/(1+t*t), 0, 0, 2*t/(1+t*t))
        Y = add(P, scale(-1,I))
        defect = dot(Y,Y)
        M = add(scale(-1, qm(X,P)), qm(P,Z))
        Q = add(scale(-1,P), scale(-1, qm(qm(X,P), Z)), qm(add(X,scale(-1,Z)), M))
        # This adjoint rotation X -> Z occurs on a single SU(2) short self-loop.
        assert abs(dot(Y,Q)) > t
        assert dot(Y,Q)**2 <= 16 * defect
        corrections += abs(dot(Y,Q)) > 2**(k-3) * defect
        for A in (X, Z, W):
            Q1 = scale(F(1,2), P)
            Q2 = add(scale(F(-1,2), P), scale(-1, qm(qm(A,P),A)))
            for q in (Q1,Q2):
                assert abs(dot(Y,q)) <= 2 * defect
                singles += 1
    assert corrections == 16
    return singles, corrections

def check_count():
    count = 0
    # Exact count of the free product-frequency majorant using
    # 4 sin^2(pi k/L) >= 16 min(k,L-k)^2/L^2.
    for H,R in product((8,12,16,24,32), (1,2,3,5,7,17,65,129)):
        L = [H,H,R]
        for t in (H,H//2,2,1):
            n = 1
            for a in L:
                n *= sum(4*t*min(k,a-k) <= a for k in range(a))
            rhs = 8 * (F(1,t**3)+F(1,R*t*t))*H*H*R
            assert 1 <= n <= rhs
            count += 1
    return count

def check_costs():
    cases = rejects = 0
    for a in range(1, 17):
        r = F(1,16**a)
        for R,e in product((1,2,7,4**a,16**a,256**a), (2,3,5)):
            # log(1/r) <= 4a. These are only tests of the algebraic losses.
            L = 1 + F(4*a, R)
            u = 1 + 4*a + F(1,R*r)
            s = r**e
            sqr = F(1,4**a)
            b = r*r + r*sqr/R
            m = r*sqr + r/R
            assert m*sqr == b
            assert m**3*r**4 <= b**4
            assert (s/r)**6 * L**3 / s**2 <= 200*b
            assert u*s**2 <= 3*b
            assert (1+4*a)**3 * (r**3+r*r/R) <= 200*b
            if R <= 4**a:
                assert R**4*r**4 <= b
                assert R**4*r**2 <= 1
            else:
                assert F(1, R**4) <= b
            # Losing all near-zero gauge directions at cost sqrt(r) per mode
            # rather than sqrt(r) * m cannot be substituted.
            rejects += sqr > 100*b
            cases += 1
    assert rejects > 0
    return cases, rejects

if __name__ == "__main__":
    print("embedded resolvents and failed projection shortcut", *check_resolvents())
    print("single-coordinate estimates and repeated-edge corrections", *check_repeated())
    print("rectangular frequencies", check_count())
    print("scale comparisons and unweighted losses rejected", *check_costs())
