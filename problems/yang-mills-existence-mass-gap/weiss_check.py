"""Rational root prices, range inequalities, and lattice correction."""
from fractions import Fraction as Q
from itertools import combinations,product

def lattice():
    # Spherical average of sum of coordinate fourth powers on S^2 equals 3/5.
    radial=Q(5*4*3,24)*(1+Q(3,5))
    assert radial==4
    f=lambda t:t*(1-t)
    n=0
    for l in range(2,81):
        for j in range(1,l):
            t=Q(j,l)
            b4=t**4-2*t**3+t**2
            b6=t**6-3*t**5+Q(5,2)*t**4-Q(1,2)*t*t
            assert b4==f(t)**2 and -2*b6==b4*(1+2*f(t))
            n+=1
    ratio=Q(2,15)*(Q(1,6)+2*Q(1,30))/Q(1,6)
    assert ratio==Q(14,75)
    return n,radial,ratio

def roots():
    tests=tri=0
    for q in range(2,8):
        for k in range(1,q):
            m=[Q(k,q)-1]*k+[Q(k,q)]*(q-k)
            assert sum(m)==0
            assert q*sum(x*x for x in m)==k*(q-k)
            assert sum(abs(a-b) for a,b in combinations(m,2))==k*(q-k)
            for p in product(range(-2,2),repeat=q):
                if sum(p)!=-k:
                    continue
                d=sum(abs(a-b) for a,b in combinations(p,2))
                assert d>=k*(q-k)
                assert (d==k*(q-k))==(max(p)-min(p)==1)
                tests+=1
            for j in range(q):
                if j==k or not j:
                    continue
                h=(k-j)%q
                assert k*(q-k)<j*(q-j)+h*(q-h)
                tri+=1
    return tests,tri

def action():
    n=0
    for q in range(2,9):
        for k in range(1,q):
            for a in range(1,31):
                # Along a mixed root path use the common speed f(t) and
                # suppress fixed metric factors in the Cauchy identity.
                t=Q(a,31)
                f=t*(1-t)
                F=lambda t:t*t/2-t**3/3
                assert F(1-t)+F(t)==Q(1,6)
                costs=[f if i<k<=j else 0 for i,j in combinations(range(q),2)]
                assert sum(x*x for x in costs)==k*(q-k)*f*f
                n+=1
    return n
if __name__=="__main__":
    print("Bernoulli values, radial coefficient, wall correction / pi²",*lattice())
    print("integer lift prices and strict root triangles",*roots())
    print("two-block action checks",action())
