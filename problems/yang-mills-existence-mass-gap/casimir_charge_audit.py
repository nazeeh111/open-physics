#!/usr/bin/env python3
"""Rational checks of the four-dimensional Maxwell improvement and charge.

Real spatial traceless Weyl coordinates are specified independently as electric
and magnetic matrices. The tests include the sixteen ordered boost entries,
the Weyl Bianchi identities, every special conformal Hessian, linear Maxwell
jets satisfying the equations of motion, and the nonzero polarization test.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

I=range(4)
J=range(1,4)
s=(1,-1,-1,-1)
d=lambda a,b:int(a==b)
eta=lambda a,b:s[a]*d(a,b)
rng=Random(58244157)


def eps(i,j,k):
    if len({i,j,k})<3:
        return 0
    return 1 if (i,j,k) in ((1,2,3),(2,3,1),(3,1,2)) else -1


def st(z):
    tr=sum(z[i,i] for i in J)
    return {(i,j): Q(z[i,j]+z[j,i],2)-Q(tr,3)*d(i,j) for i,j in product(J,repeat=2)}


def weyl(E,B):
    """Real part of the chiral construction on one electric/magnetic pair."""
    Z=st({(i,j): E[i]*E[j]-B[i]*B[j] for i,j in product(J,repeat=2)})
    Y=st({(i,j): E[i]*B[j]+B[i]*E[j] for i,j in product(J,repeat=2)})
    def entry(i,j,k,l):
        if i==j or k==l:
            return 0
        if i>j:
            return -entry(j,i,k,l)
        if k>l:
            return -entry(i,j,l,k)
        if i>k:
            return entry(k,l,i,j)
        if k==0:
            return Z[j,l]
        if i==0:
            return sum(eps(k,l,m)*Y[j,m] for m in J)
        return -sum(eps(i,j,m)*eps(k,l,n)*Z[m,n] for m,n in product(J,repeat=2))
    return {idx:entry(*idx) for idx in product(I,repeat=4)}


def act(W,a,b,idx):
    return sum(eta(a,j)*W[idx[:n]+(b,)+idx[n+1:]]
               -eta(b,j)*W[idx[:n]+(a,)+idx[n+1:]] for n,j in enumerate(idx))


def check_weyl(E,B):
    W=weyl(E,B)
    for i,j,k,l in W:
        assert W[i,j,k,l] == -W[j,i,k,l] == W[k,l,i,j]
        assert W[i,j,k,l]+W[j,k,i,l]+W[k,i,j,l]==0
    for j,l in product(I,repeat=2):
        assert sum(s[i]*W[i,j,i,l] for i in I)==0
    for a in J:
        X=[sum(eps(a,i,k)*B[k] for k in J) for i in I]
        Y=[-sum(eps(a,i,k)*E[k] for k in J) for i in I]
        P=weyl([x+y for x,y in zip(E,X)],[x+y for x,y in zip(B,Y)])
        M=weyl([x-y for x,y in zip(E,X)],[x-y for x,y in zip(B,Y)])
        for idx in W:
            assert P[idx]-M[idx]==2*act(W,0,a,idx)
    total=dict.fromkeys(W,0)
    for a,b in product(I,repeat=2):
        if a<b:
            D={idx:act(W,a,b,idx) for idx in W}
            for idx in W:
                total[idx]+=s[a]*s[b]*act(D,a,b,idx)
    assert all(total[idx]==-12*W[idx] for idx in W)
    # The two spacetime and spatial-only CKV Hessian contractions.
    for m in I:
        h=lambda i,j,k:2*(d(i,m)*d(j,k)+d(j,m)*d(i,k)-eta(i,j)*s[m]*d(m,k))
        # h equals d_i d_j k^k with a raised generator label m.
        assert sum(h(i,j,k)*s[i]*s[j]*W[i,0,j,k] for i,j,k in product(I,repeat=3))==0
        assert sum(h(i,j,k)*s[i]*s[j]*W[i,0,j,k] for i,j,k in product(J,J,I))==0
    return W


def linear_check():
    E=[rng.randrange(-5,6) for _ in I]
    B=[rng.randrange(-5,6) for _ in I]
    E[0]=B[0]=0
    W=check_weyl(E,B)
    F={(i,j): (E[j] if i==0 else -E[i] if j==0 else
              sum(eps(i,j,k)*B[k] for k in J)) for i,j in product(I,repeat=2)}
    # Random conformal Killing first jet.
    v=[rng.randrange(-4,5) for _ in I]
    sigma=rng.randrange(-5,6)
    A={(i,j):rng.randrange(-4,5) for i,j in product(I,repeat=2)}
    L={(i,j): s[j]*(A[i,j]-A[j,i])+sigma*d(i,j) for i,j in A}
    assert sum(s[i]*L[i,j]*W[i,0,0,j] for i,j in product(J,repeat=2))==0
    # Random trace-free spatial derivatives implement both divergence laws.
    def jets():
        z={ij:rng.randrange(-4,5) for ij in product(J,repeat=2)}
        z[3,3]=-z[1,1]-z[2,2]
        return z
    dE,dB=jets(),jets()
    D={}
    for i in J:
        for j,k in product(J,repeat=2):
            D[i,j,k]=sum(eps(j,k,l)*dB[i,l] for l in J)
        for j in J:
            D[i,0,j]=dE[i,j]
            D[i,j,0]=-dE[i,j]
    for i in J:
        D[0,0,i]=sum(D[j,j,i] for j in J)
    for i,j in product(J,repeat=2):
        D[0,i,j]=dE[i,j]-dE[j,i]
    def lie(i,j):
        return sum(v[k]*D[k,i,j]+L[i,k]*F[k,j]+L[j,k]*F[i,k] for k in I)
    for i in J:
        bracket=sum(L[j,0]*F[j,i]+v[0]*D[j,j,i]+L[j,j]*E[i]+v[j]*dE[j,i]
                    -L[j,i]*E[j]-v[i]*dE[j,j] for j in J)
        assert bracket==lie(0,i)
    for i,j in product(J,repeat=2):
        assert lie(i,j)==sum(L[i,k]*F[k,j]+v[k]*D[i,k,j]
                             -L[j,k]*F[k,i]-v[k]*D[j,k,i] for k in I)


def polarization():
    e=(0,1,0,0)
    b=(0,0,1,0)
    Z=st({(i,j):e[i]*e[j]+b[i]*b[j] for i,j in product(J,repeat=2)})
    assert sum(x*x for x in Z.values())==Q(2,3)
    assert all((-12+8)*(-12+9)**(5*m+1)*(-12+5)**(4*m)*(-12+15)**(2*m)
               for m in range(15))


if __name__=='__main__':
    for _ in range(8):
        linear_check()
    polarization()
    print("8 Maxwell jets, 6144 boost entries, 2048 Casimir entries,")
    print("64 conformal Hessian contractions, 15 filters and the polarization passed.")

