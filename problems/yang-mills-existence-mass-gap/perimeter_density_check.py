"""Exact tests for product density curvature cost and Casimir contraction."""
from fractions import Fraction as Q
from itertools import product


def test():
    profiles=casimir=invalid=0
    for S in range(1,33):
        # A common endpoint perturbation distributed over all S increments.
        assert sum(Q(1,S)**2 for _ in range(S))==Q(1,S)
        for j in range(S):
            assert Q(j+1,S)-Q(j,S)==Q(1,S)
            profiles+=1
        for beta,l in product((1,4,19,43,139),range(1,13)):
            x=Q(l*(l+2),6*beta)
            y=(1+x)**S
            assert y>=1+S*x
            # 1-(1+S*x)^(-1/2) >= min(1,S*x)/4, squared form.
            rhs=1-min(1,S*x)/4
            assert (1+S*x)*rhs*rhs>=1
            invalid+=((1+x)*rhs*rhs<1)
            casimir+=1
    assert invalid>0
    return profiles,casimir,invalid


def separation():
    count=0
    for S in range(1,14):
        for l in range(1,S+1):
            H=4*S+9
            T=4*l+9
            for a,b in product((0,2*S+2,H-2*S-2),(0,2*l+2,T-2*l-2)):
                if not (a or b):
                    continue
                first={(j,0) for j in range(S)}
                second={((j+a)%H,b) for j in range(S)}
                opposite={((j+a)%H,(b+l)%T) for j in range(S)}
                assert first.isdisjoint(second | opposite)
                assert all((j,(k+1)%T) not in second and (j,(k-1)%T) not in second
                           for j,k in first)
                count+=1
    return count


if __name__=="__main__":
    print("increment slopes, Casimir products, one-factor failures:",*test())
    print("marked side comparisons:",separation())
