#!/usr/bin/env python3
"""Finite exact controls accompanying Center sectors and exponentially small gaps.

Use python3 -IB neutral_volume_check.py. These calculations do not test
semigroup convergence, compactness, reflection positivity, or continuum physics.
"""
from fractions import Fraction as F
from itertools import product
from math import comb


def mul(a,b):
    w,x,y,z=a
    t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)


def inverse(a):
    return a[0],-a[1],-a[2],-a[3]


def word(*values):
    y=(1,0,0,0)
    for x in values:
        y=mul(y,x)
    return y


def chord2(x,y):
    return sum((a-b)**2 for a,b in zip(x,y))


def seam_tests():
    unit=[tuple(s*(i==j) for j in range(4))
          for i in range(4) for s in (-1,1)]
    n=wrong=0
    for h,g,u,b in product(unit,repeat=4):
        lifted=chord2(h,word(u,g,b))
        seam=chord2(word(inverse(h),u,g),inverse(b))
        assert lifted==seam
        wrong+=lifted!=chord2(word(inverse(h),u,g),b)
        n+=1
    assert wrong>0
    mixed=0
    for p,t,z in product(unit,unit,unit[:2]):
        mixed+=1
        assert word(inverse(p),t,z,inverse(t))==word(inverse(p),z)
    print('Quaternion seam identities, inverse-twist failures, mixed center checks',n,wrong,mixed)


def phase_tests():
    total=opposite=0
    for q in range(2,14):
        H=4*q
        for x,y,m,k in product([0,1,H-1],[0,1,H-1],range(q),range(q)):
            # D_k tau_y = S_{exp(i k y)} tau_y D_k.
            lhs=(m-k*x)%q
            rhs=(m-k*((x+y)%H)+k*y)%q
            assert lhs==rhs
            opposite+=lhs!=(m-k*((x+y)%H)-k*y)%q
            assert (-k*((x+1)%H)+k*x)%q==(-k)%q
            total+=1
    assert opposite>0
    print('Periodic seam phases and reversed momentum failures',total,opposite)


def winding_tests():
    total=0
    for R in range(1,20):
        # coefficient of the adjacency step polynomial on one twisted circle
        for j in range(3*R+1):
            diff=sum(comb(j,k)*2*R for k in range(j+1)
                     if (2*k-j)%R==0 and ((2*k-j)//R)%2)
            assert diff>=0 and (j>=R or not diff)
            if j==R: assert diff==4*R
            total+=1
    print('Paired cycle walks at twist pi, including loops and parallel links',total)


def deterministic_budget():
    count=0
    for d,H,k in product(range(2,10),[16,32,48,64,96],[1,2,4,8,16,32]):
        M=H**d
        rho=F(1,k)
        E=M*rho*rho/(H**4)
        # The two error budgets before random rounding.
        r=M*rho**2/H**2
        assert r==E*H**2
        weight=M+M*rho**2/rho
        upper=weight*rho/H**2+r/rho
        target=M*rho/H**2
        assert target**2==M*E
        assert upper<=3*target
        count+=1
    print('Deck, singular-value weight and curvature budgets',count)


def determinant_check():
    count=0
    for k in range(1,36):
        p=[F(3),F(4),F(1,k)]
        x=[F(-4),F(3),F(0)]
        P=sum(a*a for a in p)
        X=sum(a*a for a in x)
        assert sum(a*b for a,b in zip(x,p))==0
        # T = r I + (1-r) p p^T / P, with unnormalized test x.
        for j in range(1,8):
            r=F(j,8)
            total=restricted=0
            for a,b in product(range(3),repeat=2):
                entry=r*(a==b)+(1-r)*p[a]*p[b]/P
                val=entry*(p[a]*x[b]-x[a]*p[b])**2/(2*p[a]*p[b]*X)
                total+=val
                if max(a,b)<2: restricted+=val
            assert total==1-r and restricted>=total/2
            count+=1
    print('Normalized kernel determinants and common mass restrictions',count)


def heat_cost():
    count=unsafe=0
    for t in range(2,50):
        J=t**4
        sigma=F(1,t)
        assert J*(sigma**3+sigma*sigma**2)==2*t
        for j in range(0,t+1):
            length=F(j,t)
            m=1+j*j
            h=sigma**2/m
            assert (length/m)**2<=h
            unsafe+=length**2>sigma**2
            count+=1
    assert unsafe>0
    print('Adaptive tube subdivisions and failures at a single fast step',count,unsafe)


def conditional_oscillator():
    # Exact scalar bridge on a discrete interval. The interior mean solves
    # -Delta y + c y = 0. A positive central patch suppresses its midpoint.
    total=0
    for n in range(4,23,2):
        for a in range(1,9):
            c=F(a,n*n)
            # Transfer the affine dependence on the unknown left slope.
            y=[(F(1),F(0)),(F(1),F(1))]
            for t in range(1,n):
                step=c if n<=4*t<=3*n else 0
                y.append(tuple((2+step)*x-z for x,z in zip(y[-1],y[-2])))
            slope=(1-y[-1][0])/y[-1][1]
            h=[x+slope*z for x,z in y]
            assert h[0]==h[n]==1
            assert 0<h[n//2]<1
            for t in range(1,n):
                a0=h[t-1]
                b=h[t]
                d=h[t+1]
                step=c if n<=4*t<=3*n else 0
                assert a0*a0+d*d-2*b*b==(a0-b)**2+(d-b)**2+2*step*b*b
            total+=1
    print('Scalar bridge second-difference and strict contraction checks',total)


def moment_scaling():
    count=loss=0
    # A fixed unweighted event probability alone fails as J grows.
    for H,d,k in product([4,8,16,32],range(2,7),range(1,20)):
        t=2**k
        M=H**d
        J=t**4
        lam=F(1,J**4*H**2)
        T=H+t
        assert J*T*lam<=1
        assert M+T<=3*M*t
        loss+=M<=30 and F(t*t,2**M)>1
        count+=1
    assert loss>0
    print('Admissible residual moment schedules and unweighted shortcut failures',count,loss)


def angular_tails():
    # In codimension two complex, the negative third moment is summable.
    # A square complex matrix has only one remaining complex direction.
    for n in [1,5,10,20,40]:
        regular=sum(F(2**(3*j),2**(4*j)) for j in range(n))
        square=sum(F(2**(3*j),2**(2*j)) for j in range(n))
        assert regular<2 and square==2**n-1
    print('Dyadic codimension tests',5)


if __name__=='__main__':
    for check in [seam_tests,phase_tests,winding_tests,deterministic_budget,
                  determinant_check,heat_cost,conditional_oscillator,
                  moment_scaling,angular_tails]:
        check()
