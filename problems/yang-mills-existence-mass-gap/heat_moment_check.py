"""Exact Hankel and tail controls for the polynomial vacuum criterion."""
from fractions import Fraction as Q
from math import factorial


def polynomial(points):
    # P(z) = product (1 - z/x), with P(0)=1.
    v = [Q(1)]
    for x in points:
        v = [a-b/x for a,b in zip(v+[Q(0)],[Q(0)]+v)]
    return v


def moments():
    total = 0
    for n in range(1,21):
        points = [Q((i+1)**2,n+1) for i in range(n)]
        P = polynomial(points)
        assert P[0]==1 and len(P)==n+1
        for atom in (Q(0),Q(1,11),Q(3,7)):
            raw = [sum((i+1)*x**k for i,x in enumerate(points))
                   + (atom if k==0 else Q(0)) for k in range(2*n+3)]
            def form(v,r=0,remove=0):
                return sum(a*b*(raw[i+j+r]-(remove if i+j+r==0 else 0))
                           for i,a in enumerate(v) for j,b in enumerate(v))
            # The shifted and unshifted matrices become singular even
            # though the raw zeroth moment may be arbitrarily large.
            assert form(P)==atom and form(P,remove=atom)==0
            assert form(P+[Q(0)],remove=atom+Q(1,100))<0
            assert form(P,1)==form(P,1,atom)==0
            total += 1
    return total


def time_terms():
    # Monomial charge moments against high temporal derivatives vanish
    # when the derivative order exceeds the time degree.
    checks = 0
    for k in range(1,24):
        for d in range(2*k):
            shift = sum((-1)**j * factorial(2*k)//(factorial(j)*factorial(2*k-j))
                        *j**d for j in range(2*k+1))
            assert shift==0
            checks+=1
    return checks


def tail():
    checks = 0
    for a in (Q(1,7),Q(1),Q(9,2)):
        for d in range(21):
            for J in (1,3,5,8,12):
                value = sum((1+a**d * 2**(d*j))*Q(1,2**((d+1)*(j-1)))
                            for j in range(J+1,J+41))
                assert 0 < value <= (1+a**d)*Q(2**(d+1),2**J)
                checks+=1
    return checks


if __name__=="__main__":
    print(moments(),"moment atom tests,",time_terms(),"finite derivative tests,",
          tail(),"dyadic remainder tests")
