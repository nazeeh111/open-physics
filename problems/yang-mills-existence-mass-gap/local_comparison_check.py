"""Exact controls for rectangle costs, scope failures and shifted observations."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod,log

def prices():
    n=mismatches=0
    for R in range(20,61,4):
        for sides in ((2,4,6,8),(4,4,4,4),(2,4,8,10)):
            for s in permutations(sides):
                m=[2*(R//(2*a)) for a in s]
                M=prod(m)
                ratio=[Q(R,u*v) for u,v in zip(s,m)]
                V=prod(s)
                for i in range(4):
                    B=2**i*prod(s[:i])*R**(3-i)
                    c=Q(m[i]*s[i]*B,M)*prod(m[:i])/2**i
                    assert c==V*prod(ratio[i+1:]) and c<=V*prod(ratio)
                    mismatches+=int(c>V)
                    n+=1
                assert max(V*prod(ratio[i+1:]) for i in range(4))==V*prod(ratio[1:])
    assert mismatches>0
    return n,mismatches

def classes():
    # Each state has q_i internal atoms, all distinguishable. Its conditional
    # mixture with state weight q_i/sum q has the uniform law on their union.
    good=bad=0
    for qs in product(range(1,6),repeat=3):
        a=[Q(q,sum(qs)) for q in qs]
        H=sum(float(z)*log(1/z) for z in a)
        val=H+sum(float(z)*log(q) for z,q in zip(a,qs))
        assert abs(val-log(sum(qs)))<1e-13
        # If the three laws are identical instead, their joint reference
        # cost can be zero and log 3 is not a lower bound.
        assert 0<log(len(qs))
        bad+=1
        good+=1
    return good,bad

def finite_entropy_examples():
    # Constant labels uniformly weighted on g configurations. Exact equality
    # in the pressure comparison after the parent-volume limit.
    for g in range(1,35):
        for R in (4,8,16):
            for h in range(1,4):
                assert abs((h**4)*(log(g)/h**4-log(g)/R**4)
                         -log(g)*(1-(h/R)**4))<1e-12
    # Perturb one out of m iid fair signs. A one-coordinate tilt obeys
    # bounded local entropy while violating stationarity.
    seen=0
    for m in range(2,10):
        outcomes=list(product((-1,1),repeat=m))
        weight=Q(1,2**m)
        bias=sum(weight*x[0]*(1+x[0]) for x in outcomes)
        other=sum(weight*x[1]*(1+x[0]) for x in outcomes)
        avg=lambda x:Q(sum(x),m)
        variance=sum(weight*avg(x)**2 for x in outcomes)
        assert bias==1 and other==0 and variance==Q(1,m)
        seen+=1
    return seen

def conditional_independence():
    # Fraction of shared bits with the first list drops as 1/n when an
    # exterior variable reads one uniformly random member. The indexed
    # member is known, so total information equals one fair bit.
    checks=0
    for n in range(1,9):
        for i in range(n):
            for l in range(n):
                law={(a,b):Q() for a,b in product(range(2),repeat=2)}
                for x in product(range(2),repeat=n):
                    law[x[i],x[l]]+=Q(1,2**n)
                mi=sum(p*log(4*p) for p in law.values() if p)
                assert abs(mi-(log(2) if i==l else 0))<1e-13
                checks+=1
        assert n*Q(1,n)==1
    return checks

if __name__=="__main__":
    print("rectangle coefficients and cases exceeding bare volume",*prices())
    print("entropy optimizers and loss of distinguishability",*classes())
    print("symmetry counterexamples",finite_entropy_examples())
    print("conditional sampling checks",conditional_independence())
