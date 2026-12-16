"""Exact discriminating controls for collar-information, §§6–8."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def tilted_binary(n):
    # Fixed J. A,C replicas under an arbitrary positive table tilted by C.
    table = {(a,c):F((n+1)**(1+a)+c*(3-a)+(a+c+1)**2)
             for a,c in product(range(2),repeat=2)}
    tilt = (F(1,n+1),F(1))
    D = sum(w*tilt[c] for (a,c),w in table.items())
    p = {(a,c):w*tilt[c]/D for (a,c),w in table.items()}
    bar = {(a,c):sum(p[a,k] for k in range(2))*sum(p[k,c] for k in range(2))
           for a,c in p}
    # Compare logarithms as formal coefficients, so no numerical logs occur.
    coeff=defaultdict(F)
    empty=F(0)
    for a,b,c,d in product(range(2), repeat=4):
        joint=p[a,c]*p[b,d]
        empty+=joint*p[a,d]*p[b,c]/(p[a,c]*p[b,d])
        assert p[a,c]*p[b,d]/(p[a,d]*p[b,c]) == table[a,c]*table[b,d]/(table[a,d]*table[b,c])
        coeff[a,c]+=joint
        coeff[b,d]+=joint
        coeff[a,d]-=joint
        coeff[b,c]-=joint
    assert empty==1
    assert all(coeff[x]==2*(p[x]-bar[x]) for x in p)
    assert all(sum(coeff[a,c] for c in range(2))==0 for a in range(2))
    assert all(sum(coeff[a,c] for a in range(2))==0 for c in range(2))


def sharp(n):
    d=F(1,2**n)
    # W=2*pi(J), pi=(1-d,d). Haar averaging the shared variable J
    # gives W_bar=1. The Hellinger bound is saturated, the full moment explodes.
    pi=(1-d,d)
    hell=sum(a/(2*a) for a in pi)
    full=sum(a/(2*a)**2 for a in pi)
    assert hell==1
    assert full==1/(4*d*(1-d)) and full>2**(n-2)
    # Instead W=2*pi(C), Gamma=1_{C=1}. Averaging C hits the tilt.
    assert 1/(2*d)>1
    assert 1/(2*d)<=1/d
    lam=F(1,n+2)
    gamma=1/(2*(1-lam))
    assert 0 < gamma < 1 and gamma*(1-lam)==F(1,2) and 12*gamma-2>=4
    for logratio in (-n,0,n):
        Xi=max(logratio,0)
        assert gamma*(lam*logratio-Xi)<=-F(1,2)*logratio
    # At p=4 the Bernoulli noisy-copy error is asymptotic to d^(1/4).
    tv=2*d*(1-d)**2
    ratio4=(1-d)**6*d
    assert ratio4/tv==(1-d)**4/2
    assert ratio4/tv**2==(1-d)**2/(4*d)


if __name__=="__main__":
    for n in range(2,66):
        tilted_binary(n)
        sharp(n)
    print("64 exact tilted replica tables and 64 rare-event families passed")
    print("The full repaired ratio diverges despite unit Hellinger moment")
    print("A repair hitting the tilt forces an inverse-mean loss of order 1/w")
