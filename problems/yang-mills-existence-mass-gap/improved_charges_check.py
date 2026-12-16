#!/usr/bin/env python3
"""Finite exact checks for the improved translation charge paper.

Uses rational arithmetic. The checks cannot prove estimates on field domains,
boundary values, or large-separation Yang--Mills correlation functions.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import factorial, prod
from random import Random

rng = Random(725615643)
I = range(4)
J = range(1, 4)
sign = (1, -1, -1, -1)
eta = lambda i, j: sign[i] if i == j else 0


def stf():
    a, b, c, d, e = [rng.randrange(-12, 13) for _ in range(5)]
    return ((a,b,c),(b,d,e),(c,e,-a-d))


def eps(i,j,k):
    if len({i,j,k}) != 3:
        return 0
    return 1 if (i,j,k) in ((1,2,3),(2,3,1),(3,1,2)) else -1


def hook_case(axis, scale):
    """Apply an actual Lorentz boost to a rest hook, then contract indices."""
    M, N = stf(), stf()
    assert any(any(row) for row in M)
    B = dict.fromkeys(product(I, repeat=3), 0)
    for i,j in product(J, repeat=2):
        B[0,i,j] = M[i-1][j-1]
        B[i,0,j] = -B[0,i,j]
        for k in J:
            B[i,j,k] = sum(eps(i,j,l)*N[l-1][k-1] for l in J)
    L = [[Q(i == j) for j in I] for i in I]
    v = Q(scale)
    L[0][0] = L[axis][axis] = (v+1/v)/2
    L[0][axis] = L[axis][0] = (v-1/v)/2
    mass = Q(7,3)
    q = [mass*L[i][0] for i in I]
    assert sum(sign[i]*q[i]**2 for i in I) == mass**2
    for slot in I[:3]:
        out = {}
        for r in product(I, repeat=3):
            out[r] = sum(L[r[slot]][i]*B[r[:slot]+(i,)+r[slot+1:]] for i in I)
        B = out
    for i,j,k in product(I, repeat=3):
        assert B[i,j,k] == -B[j,i,k]
        assert B[i,j,k]+B[j,k,i]+B[k,i,j] == 0
    for i,j in product(I, repeat=2):
        assert sum(sign[k]*q[k]*B[i,j,k] for k in I) == 0
        assert sum(sign[k]*B[k,i,k] for k in I) == 0
    V = {(i,j):sum(sign[k]*q[k]*B[k,i,j] for k in I)
         for i,j in product(I, repeat=2)}
    assert all(V[i,j] == V[j,i] for i,j in product(I, repeat=2))
    assert sum(sign[k]*V[k,k] for k in I) == 0
    for j in I:
        assert sum(sign[i]*q[i]*V[i,j] for i in I) == 0

    def angular(l, a, r):
        ans = Q(0)
        for pos, b in enumerate(r):
            ans += eta(l,b)*B[r[:pos]+(a,)+r[pos+1:]]
            ans -= eta(a,b)*B[r[:pos]+(l,)+r[pos+1:]]
        return ans

    W = {}
    for l,i,j in product(I, repeat=3):
        rot = sum(sign[a]*angular(l,a,(a,i,j)) for a in I)
        assert rot == -2*B[l,i,j]+B[i,j,l]
        W[l,i,j] = 8*B[l,i,j]+2*rot
        assert W[l,i,j] == 4*B[l,i,j]+2*B[i,j,l]
    U = {(l,i,j): W[l,i,j]-W[i,l,j] for l,i,j in product(I, repeat=3)}
    assert all(U[r] == 6*B[r] for r in B)
    defect = {(i,j):sum(sign[k]*q[k]*U[k,i,j] for k in I)
              for i,j in product(I, repeat=2)}
    assert all(defect[t] == 6*V[t] for t in V)
    assert any(defect[t] != 4*V[t] for t in V)


def symbol_case(indices, q, mu):
    """Independent product-rule expansion for one coordinate monomial."""
    n = len(indices)

    def other(a,b):
        return prod(q[indices[c]] for c in range(n) if c not in (a,b))

    def double(i,j):
        return eta(mu,i)*q[j]+eta(mu,j)*q[i]-eta(i,j)*q[mu]

    # Constant terms from moving D and L through the remaining factors.
    rem = sum(2*other(a,b)*double(indices[a],indices[b])
              for a in range(n) for b in range(a+1,n))
    Hess = {(i,j):0 for i,j in product(I, repeat=2)}
    for a,b in permutations(range(n),2):
        Hess[indices[a],indices[b]] += other(a,b)
    expected = (2*sign[mu]*sum(q[j]*Hess[mu,j] for j in I)
                -q[mu]*sum(sign[i]*Hess[i,i] for i in I))
    assert rem == expected
    # Linear terms in k(y-x) contribute both orders in the Hessian.
    from_linear = sum(-2*other(a,b)*double(indices[a],indices[b])
                      for a,b in permutations(range(n),2))
    assert rem+from_linear+expected == 0
    return rem != 0


def interpolate(nodes,x,power):
    return sum(Q(k)**power*prod(Q(x-j,k-j) for j in nodes if j != k)
               for k in nodes)


def main():
    hooks = 0
    for axis, scale in product(J,(1,Q(5,2),Q(3,4),Q(2,7))):
        for _ in range(3):
            hook_case(axis,scale)
            hooks += 1
    print("conformal hook, including nonzero wrong-factor controls:",hooks)
    nonzero = 0
    for _ in range(60):
        q = tuple(rng.choice((-3,-2,1,2,4)) for i in I)
        indices = [rng.randrange(4) for i in range(rng.randint(2,8))]
        for mu in I:
            nonzero += symbol_case(indices,q,mu)
    assert nonzero >= 50
    print("symbol products: 240, nontrivial Hessian terms:", nonzero)

    # The three powers of s in the transverse polarization kernel.
    weight = sum(coef*factorial(3-k)
                 for k,coef in enumerate((Q(1,2),Q(1,2),Q(1,6))))
    assert weight == Q(25,6)
    assert weight*4**5*factorial(4)/16 == 6400
    print("spacelike coefficient times pi^2: 6400")
    cases = 0
    for n in range(1,10):
        for shift in range(5):
            nodes = ([j+1 for j in range(n)] if shift == 0 else
                     [shift+4*j for j in range(n)])
            for x in (Q(-7,3), Q(0), Q(11,8)):
                for power in range(n):
                    assert interpolate(nodes,x,power) == x**power
                    cases += 1
    print("Lagrange reproduction:", cases)
    for n in range(16,65):
        R = 2**n
        d,r = R//n, 2**(n//2)
        for k in range(1,15):
            ts = (-d-k*r,-d,d,d+k*r)
            assert all(y-x >= r for x,y in zip(ts,ts[1:]))
        for jj in product(range(3), repeat=4):
            pts = [b+i+1+4*j for i,(b,j) in enumerate(zip((8*R,0,0,8*R),jj))]
            assert len({x%4 for x in pts}) == 4
    for den in range(1,16):
        z = Q(17,den)
        xs = [z*Q(2)**j for j in range(-30,31)]
        assert sum(x**4/(1+x)**8 for x in xs) < Q(32,15)
    print("time gaps: 686, spatial configurations: 3969, dyadic bounds: 15")


if __name__ == "__main__":
    main()

