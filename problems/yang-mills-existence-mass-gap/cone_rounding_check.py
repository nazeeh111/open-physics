"""Exact tests of cone order, occupancy, replacement and pressure identities."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def fall(t,n):
    v=Q(1)
    for j in range(n):
        v*=t-j
    return v


def signs():
    good=old_bad=below=0
    for alpha in (Q(1),Q(3,2),Q(5,2),Q(3)):
        for n in range(13):
            r=n*(alpha+1)/2+1
            assert r>n
            for j in range(n+1):
                assert comb(n,j)*fall(r,j)*fall(r,n-j)>0
                good+=1
            old_bad+=n*(alpha+1)/2-2<=n
    for a in range(0,20):
        alpha=Q(a,20)
        t=Q(1)
        r=(1+alpha)/2
        lhs=t*t-r*r-(1+alpha)*t*(t-r)
        assert lhs==(t-r)*(r-alpha*t)>0
        below+=1
    return good,old_bad,below


def floors():
    # Finite positive measures at p with cutoff ≥p, damping q^j.
    tests = local = 0
    for p in range(4):
        for q in (Q(1,2),Q(3,4),Q(7,9)):
            for a in product((Q(1,4),Q(3,4),Q(5,4)),repeat=5):
                A=Q(0)
                err=Q(0)
                d=Q(0)
                rounded=Q(0)
                for i,v in enumerate(a):
                    b=A
                    A+=v
                    err+=(v-(int(A)-int(b)))*q**(p+i)
                    d+=(A-int(A))*q**(p+i)*(1-q)
                    rounded+=int(v)*q**(p+i)
                d+=(A-int(A))*q**(p+len(a))
                assert err==d and 0<=err<=q**p
                local+=sum(v*q**(p+i) for i,v in enumerate(a))-rounded>q**p
                tests+=1
    assert local
    return tests,local


def prescribed():
    # x=e^(P g), w=W(P), u=e. The test only uses u>1.
    tests=low=0
    for x,w,u in product(range(1,15),range(1,40),(Q(2),Q(5,2),Q(3))):
        maximum=x*w
        Tfactor=maximum*u
        new=(maximum*u*u)**2
        assert new/Tfactor>=maximum
        assert w/(w*u)<1
        low+=maximum*u*u/Tfactor<maximum
        tests+=1
    return tests,low


def radial():
    # f(t,x)/t and all powers are invariant under rotations. Compare
    # squared reciprocal radii, including simultaneous three-component shifts.
    tests=0
    for t in range(1,15):
        for p in product(range(-4,5),repeat=3):
            radius=t*t+sum(x*x for x in p)
            new=Q((t+p[0])**2+(t-p[0])**2,2)+p[1]**2+p[2]**2
            assert new==radius and Q(1,new)<=Q(1,t*t)
            tests+=1
    return tests


if __name__=="__main__":
    print("Leibniz terms, failures without +3 factor, velocity obstructions",*signs())
    print("cumulative floor tests, pointwise floor failures",*floors())
    print("prescribed gaps, reduced compensation failures",*prescribed())
    print("simultaneous tilt comparisons",radial())
