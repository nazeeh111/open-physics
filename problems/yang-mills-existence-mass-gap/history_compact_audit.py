"""Finite controls for singular-mark predictions and rank approximation."""
from fractions import Fraction as Q
from itertools import product


def spectral():
    """Two independent stationary signs with positive eigenvalues.
    At times -R,R their values are the compact boundary in one dimension.
    """
    n=0
    for u,v in product(range(1,7),repeat=2):
        for R in range(1,6):
            for d in range(R+1,R+4):
                for t in range(d+1,d+7):
                    m=nrm=c=b=0
                    for amp,lam in ((2,Q(u,7)),(-3,Q(v,7))):
                        # E(X0|X_{-R},X_R)=lam^R/(1+lam^{2R})(X_{-R}+X_R)
                        m+=amp**2*2*lam**(2*R)/(1+lam**(2*R))
                        nrm+=amp**2*lam**(2*(t-R))
                        c+=amp**2*lam**t
                        b+=amp**2*lam**(2*(t-d))
                    assert c*c<=nrm*m and nrm<=b
                    assert nrm>sum(amp**2*lam**(2*t)
                        for amp,lam in ((2,Q(u,7)),(-3,Q(v,7))))
                    n+=1
    return n


def rank():
    n=bad=0
    for r in range(2,33):
        # Positive integral reflection kernel with r identical nonzero
        # eigenvalues 1, so the reflection map has widths exactly 1 below rank.
        hs2=Q(r)
        for i in range(1,r):
            assert 1<=hs2/i
            if 1>hs2/(i*i):
                bad+=1
            n+=1
    assert bad
    return n,bad


if __name__=="__main__":
    print("Spectral sandwiches and failed missing margins",spectral())
    print("HS widths and naive square-power failures",rank())
