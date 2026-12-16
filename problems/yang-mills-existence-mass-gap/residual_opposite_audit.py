"""Exact tests of the opposite-slice and one-step estimates."""
from fractions import Fraction as Q
from itertools import product


def checks():
    spectral = strict = collar = growth = 0
    for n, v, q in product(range(2,7),range(1,6),range(6)):
        if q > v:
            continue
        # K=v on the diagonal, q elsewhere. The top eigenvalue is
        # v+(n-1)q, the other eigenvalue v-q. The marginal is uniform.
        den = v*v+(n-1)*q*q
        lam = v+(n-1)*q
        W = Q(n*den,lam*lam)
        assert W == 1+(n-1)*Q(v-q,lam)**2
        # The affinity here saturates the operator-norm bound.
        assert Q(lam*lam,n*den)*W == 1
        exp_info = Q(n*v*v,den)**(v*v)*Q(n*q*q,den)**((n-1)*q*q)
        assert exp_info >= W**den
        strict += int(exp_info > W**den)
        spectral += 1
    for a,b in product(range(1,9),repeat=2):
        # Diagonal powers with nonconstant marginals, affinity squared.
        den = a*a+b*b
        W = Q(den,max(a,b)**2)
        affinity2 = Q((a**3+b**3)**2,den**3)
        assert W*affinity2 <= 1
        assert (W*affinity2 < 1) == (a != b)
        spectral += 1
    for p,q in product([Q(i,13) for i in range(1,7)], repeat=2):
        # H hidden inside the box. Z and R are conditionally independent
        # given H. Marginally they are dependent, with all atoms positive.
        joint = {(h,z,r):Q(1,2)*(1-p if z == h else p)*(1-q if r == h else q)
                 for h,z,r in product(range(2), repeat=3)}
        assert all(prob > 0 for prob in joint.values())
        for h in (0,1):
            assert joint[h,0,0]*joint[h,1,1] == joint[h,0,1]*joint[h,1,0]
        pair = lambda z,r: sum(joint[h,z,r] for h in (0,1))
        assert pair(0,0)*pair(1,1) > pair(0,1)*pair(1,0)
        collar += 1
    for length in range(1,7):
        for steps in product([3,5,9], repeat=length):
            M = prod_of(steps)
            u = Q(M,2**length)
            assert M <= u**3 and Q(3,2)**length <= u
            growth += 1
    print(spectral, "affinity bounds,", strict, "strict KL tests,", collar,
          "hidden-interior controls,", growth, "width comparisons")


def prod_of(xs):
    n = 1
    for x in xs:
        n *= x
    return n


if __name__ == "__main__":
    checks()
