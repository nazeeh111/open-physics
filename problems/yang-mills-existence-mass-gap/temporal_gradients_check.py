"""Exact checkerboard, endpoint-incidence, and one-step identities.

All parts use rational arithmetic. The five-point angular quadrature
matches the second and fourth moments of the continuum profile. It tests
the algebra and the sharpness mechanism, without replacing integration.
"""
from fractions import Fraction as Q
from itertools import product


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def checkerboard():
    nodes=[Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)]
    weights=[Q(7,90),Q(16,45),Q(2,15),Q(16,45),Q(7,90)]
    assert [sum(w*u**j for u,w in zip(nodes,weights)) for j in range(5)]==[
        1,0,Q(1,3),0,Q(1,5)]
    ratios=[]
    for n in range(2,82):
        a=Q(n*n-1,n*n+1)
        b=2*a*a-1
        c,d=(a+b)/2,(b-a)/2
        m=[Q(0)]*3
        moment=[Q(0)]*3
        energy=velocity=Q(0)
        for u,w in zip(nodes,weights):
            C=(c+u*d,a,1)
            A=[x-d*u*y/dot(C,C) for x,y in zip((1,0,-c),C)]
            assert dot(A,C)==0
            energy+=w*dot(A,A)
            velocity+=w*(1+u)*dot((b,a,1),A)
            for j in range(3):
                m[j]+=w*A[j]
                moment[j]+=w*u*A[j]
        J=energy-dot(m,m)-dot(moment,moment)
        assert 0<velocity**2<6*J
        ratios.append(velocity**2/J)
    assert ratios[-1]>Q(599,100)
    assert all(a<b for a,b in zip(ratios,ratios[1:]))
    return len(ratios),len(nodes)*len(ratios)


def incidence():
    # For the shared link the contribution is |a-Ad(U)b|^2.
    # The other ten incident links contribute 5(|a|^2+|b|^2).
    tested=equal=0
    for x in product((-1,0,1),repeat=6):
        a=x[:3]
        b=x[3:]
        for b1 in (b,(-b[0],b[2],b[1]),(b[1],b[2],b[0])):
            H=dot(a,a)+dot(b1,b1)
            cost=5*H+sum((u-v)**2 for u,v in zip(a,b1))
            assert 5*H<=cost<=7*H
            equal+=(H>0 and cost==7*H)
            tested+=1
    assert equal>0
    return tested,equal


def conditional_tests():
    n=bad=0
    for j in range(1,41):
        r=Q(j,41)
        beta=r/(1-r*r)
        k=2/(1+r)
        assert 1/(1+k/(2*beta))==r
        assert beta*(1/(r+r*r)-1/(r+1))==k/(2*(1+r))
        for i in range(21):
            t=Q(i,20)
            R=r+(1-r)*t
            C=1-(1-r)*t
            z=r*R/C
            assert (r/C)/(r+z)==1/(1+r)
            assert (r/C)**2/beta == r*(1-r)*(1+r)/(C*C)
            n+=1
            bad+=((r/C)/(1+z)!=1/(1+r))
    return n,bad


if __name__=="__main__":
    print("near-sharp profiles and horizontal values:",*checkerboard())
    print("two-endpoint incidence and saturations:",*incidence())
    print("Gaussian weights and wrong-normalizer detections:",*conditional_tests())
