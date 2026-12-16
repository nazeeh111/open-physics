#!/usr/bin/env python3
"""Finite exact controls for center conditioning and spectral pairing.

The tests concern operator identities and powers; they neither assume
nor verify the input Wilson mark estimates.
"""
from fractions import Fraction as F
from itertools import product


def center_chain():
    """q symmetric wells with an internal eigenmode of eigenvalue u."""
    n=miss=0
    for q,t,u in product(range(2,12),range(5,20),[F(0),F(1,8),F(1,2),F(3,4)]):
        r=1-F(1,2**t)
        a=r+(1-r)/q
        # T=(r I+(1-r)J/q) tensor (u I+(1-u)J/2).
        # Traces of the heat powers check both sectors and multiplicities.
        for j in [1,2,3,7]:
            full=(1+(q-1)*r**j)*(1+u**j)
            diag=q*(r**j+(1-r**j)/q)*(u**j+1)
            assert full==diag
            disks=q*(a**j+(a*u)**j)
            assert disks==q*a**j*(1+u**j)
            miss+=int(full!=disks)
            n+=1
        levels=[F(1)]+[r]*(q-1)+[u]+[r*u]*(q-1)
        assert sum(x>F(7,8) for x in levels)==q
        assert max(abs(x-y) for x,y in zip(levels,[a]*q+[a*u]*q))<=1-r
        assert a<1 and (a*u)/a==u
    assert miss>0
    print('Transfer power traces and same-power compression failures',n,miss)


def spectral_mixture():
    count=wrong=0
    for q,z,k in product(range(2,15),range(1,9),range(1,9)):
        # Each label has a local mean m_i and a mean-zero two-state mode.
        m=[F((i*z)%11-5,8) for i in range(q)]
        a=[F((i+k)%5,12) for i in range(q)]
        b=sum(m)/q
        globalvar=sum((y-b)**2+u*u for y,u in zip(m,a))/q
        localvar=sum(u*u for u in a)/q
        between=sum((y-b)**2 for y in m)/q
        assert globalvar==localvar+between
        wrong+=int(globalvar!=localvar)
        count+=1
    assert wrong>0
    print('Centered spectral totals and missing label variances',count,wrong)


def sylvester():
    # Two one-dimensional spectral subspaces at a rational angle.
    checks=unguarded=0
    for n,m,p in product(range(2,15),range(3,20),range(1,7)):
        t=F(1,n)
        a=(1-t*t)/(1+t*t)
        b=2*t/(1+t*t)
        assert a*a+b*b==1
        low=1-F(1,m)
        high=low*(1-F(1,2**p))
        # A=diag(low,high), B=R A R^T. Off-block overlap is |b|.
        A00=low
        B00=a*a*low+b*b*high
        B01=a*b*(low-high)
        gap=low-high
        assert (A00-B00)**2+B01*B01==gap*gap*b*b
        assert b*b==(A00-B00)/gap
        unguarded+=int(b>gap*b)
        checks+=1
    print('Two-spectrum overlaps and failures without interval separation',checks,unguarded)


def local_support():
    count=0
    for i in range(-8,9):
        for j in range(-8,9):
            if i*i+j*j>64: continue
            for x,y in [(0,1),(1,0),(0,-1),(-1,0)]:
                assert (i+x)**2+(j+y)**2<=81
                for c,d in [(0,1),(1,0),(0,-1),(-1,0)]:
                    assert (i+x+c)**2+(j+y+d)**2<=100
                    count+=1
    print('Inner and enlarged partial-mean disk tests',count)


def sampling():
    checks=0
    for t in range(4,33):
        beta=2**(8*t)
        root=2**(4*t)
        for k in range(t+1):
            R=2**k
            H=beta
            M=H**2
            N=M*R
            s=root//(R*R)
            L=M*s
            W=root*R
            minimal=F(1,root)
            coarse=minimal+F(1,R*2**(3*t))
            assert W//8>=1
            for delta in (minimal,coarse):
                v=R**4*delta
                assert v*s>=R**2
                assert v*M/R**3==N*delta
                assert v*L==N*W*delta
                assert F(L,W*(H+1))>=F(H,2*R**3)
                assert W*W==beta*R**2
                if delta==coarse: assert v*L==N*(R+2**t)
                else: assert v*L==N*R
                checks+=1
    print('Winding, pressure, level and time-unit schedules',checks)


def signed_hit():
    tests=0
    # If sqrt(W tau) <= 1/(8 sqrt W) and ||1_G y|| < 1/(2 sqrt W),
    # the union upper bound contradicts the assumed missing-kernel norm.
    for t,H in product(range(2,33),range(4,22)):
        W=t*t
        tau=F(1,64*W**3*(H+1))
        assert W*tau<=F(1,64*W)
        upper=W*(F(1,2*t)+F(1,8*t))**2
        lower=1-W*tau-F(1,4)
        assert lower>upper
        assert F(1,4*W)-2*W*(H+1)*tau>=F(1,8*W)
        tests+=1
    print('Positive and negative part visit tests',tests)


def extended():
    count=reject=0
    for k in range(3,56):
        beta=2**(6*k)
        root=2**(3*k)
        for i in range(k+1):
            H=beta
            M=H*H
            R=2**i
            v=F(1,beta)
            W=root*R
            s=F(root,R*R)
            tau=F(1,4096*W*(H+1))
            assert R**3<=root and s>=2**k and W<=2**(4*k)
            assert v*M/R**3>=root
            assert W*tau<=F(1,4096)
            assert (1-W*tau-F(1,4))/8>(F(1,8)+F(1,64))**2
            assert (W*(H+1)+1)*tau<=F(1,32)**2
            count+=1
            reject+=v*s<1
    print('Extended schedules and failures of an unnecessary unit lower bound',count,reject)


if __name__=='__main__':
    for check in [center_chain,spectral_mixture,sylvester,local_support,sampling,signed_hit,extended]:
        check()
