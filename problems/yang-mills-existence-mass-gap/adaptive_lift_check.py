"""Dyadic square charging and threshold balancing controls."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def test_descendants():
    rows = missed = 0
    for H in (33,35):
        for p in range(5):
            s=2**p
            for v in range(p+1):
                u=2**v
                count=Counter(((x+i)%H,(y+j)%H)
                    for x,y in product(range(H),repeat=2)
                    for i,j in product(range(0,s,u), repeat=2))
                assert len(count)==H**2 and set(count.values())=={(s//u)**2}
                missed += next(iter(count.values())) != s//u
                rows += 1
    return rows,missed


def test_thresholds():
    rows=0
    for p in range(1,20):
        q=2**(8*p)
        a=Q(1,q*q)
        beta=1/a
        assert beta*a==1
        threshold=0
        cost=0
        for v in range(p):
            s=2**(8*v)
            e=Q(1,2**v)+Q(1,2**(p-v))
            threshold+=e
            cost+=(Q(1,2**(4*v))+Q(1,2**(4*(p-v)))+Q(1,2**(5*p)))/(e*e)
            assert beta*a*Q(1,s*s)*Q(1,2**(4*(p-v))) == beta*a*a*2**(12*(p-v))
            rows+=1
        assert threshold<=4 and cost<=8
    return rows


if __name__=='__main__':
    print("square counts and line-charge failures:",*test_descendants())
    print("threshold rows:",test_thresholds())
