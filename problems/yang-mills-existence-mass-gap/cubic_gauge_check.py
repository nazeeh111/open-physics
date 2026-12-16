"""Exact time increments and Abel smoothing on a finite spectral grid."""
from fractions import Fraction as Q
from itertools import product


def temporal(t,r):
    # Centered commuting word costs are norm-preserving in this finite
    # control. Noncommuting identities are in replica_causal_check.py.
    return (t-r)%5


def check_frames():
    choices=[1,4,3,2,5]
    tested=wrong=0
    for size in (1,2,3):
        for links in product(range(5),repeat=size):
            sums=bad=0
            for next_frames in product(range(5),repeat=size):
                prev=(0,)+next_frames[:-1]
                a=aa=1
                for j,(x,y,z) in enumerate(zip(links,prev,next_frames)):
                    V=temporal(y,z)
                    a*=choices[(V-x-y)%5]
                    aa*=choices[(V-x+z)%5]
                sums+=a
                bad+=aa
            assert sums==sum(choices)**size
            # Test a non-triangular weight that cancels the fresh frame.
            wrong+=sums!=bad
            tested+=1
    return tested,wrong


def check_abel():
    c=Q(1,25)
    tested=0
    for l in range(1,49):
        lam=Q(l,4)
        factor=1-c*lam
        assert 0<factor<1
        assert lam/(1-factor**2)<=1/(c*(2-12*c))
        for n in range(1,17):
            seq=[(-1)**j*(1+j%3) for j in range(n)]
            partial=[sum(seq[:j+1]) for j in range(n)]
            lhs=sum(factor**j*seq[j] for j in range(n))
            rhs=factor**(n-1)*partial[-1]+sum((factor**j-factor**(j+1))*partial[j]
                   for j in range(n-1))
            assert lhs==rhs and abs(lhs)<=max(map(abs,partial))
            tested+=1
    return tested


if __name__=="__main__":
    print("auxiliary normalizations and wrong weights:",*check_frames())
    print("Abel identities and variance factors:",check_abel())
