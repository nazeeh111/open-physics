#!/usr/bin/env python3
"""Independent algebra tests for the conditional variance and strip proof."""
from fractions import Fraction as F
from math import factorial, exp

def transpose(a):
    return tuple(zip(*a))

def mult(*args):
    a, *rest = args
    for b in rest:
        a = tuple(tuple(sum(x*y for x,y in zip(row,col))
                        for col in transpose(b)) for row in a)
    return a

def diag(*xs):
    return tuple(tuple(F(x) if i==j else F(0) for i,x in enumerate(xs))
                 for j in range(len(xs)))

def tr(a):
    return sum(row[i] for i,row in enumerate(a))

def combinations(a,b,w=F(1)):
    return tuple(tuple(x+w*y for x,y in zip(r,s)) for r,s in zip(a,b))

def averaged_test():
    # K=V^T D V has a boundary-dependent conditional mean.
    # Choose delta=1 so L=(K_ii+I)^(-1/2) is rational.
    V=((1,0,0,F(1,2)),(0,1,0,-F(1,3)),(0,0,1,F(1,10)),(0,0,0,1))
    inv=((1,0,0,-F(1,2)),(0,1,0,F(1,3)),(0,0,1,-F(1,10)),(0,0,0,1))
    assert mult(V,inv)==diag(1,1,1,1)
    d=diag(3,8,15,7)
    K=mult(transpose(V),d,V)
    C=mult(inv,diag(F(1,3),F(1,8),F(1,15),F(1,7)),transpose(inv))
    assert mult(K,C)==diag(1,1,1,1)
    L=diag(F(1,2),F(1,3),F(1,4))+((0,0,0),)
    J=mult(L,transpose(L))
    B0=mult(transpose(L),L)
    KL=mult(transpose(L),K,L)
    assert combinations(KL,B0)==diag(1,1,1)
    failures=0
    for t in range(1,7):
        s=F(t,32)
        b=((1,s,F(1,5),0),(s,2,s,F(1,8)),(F(1,5),s,4,0),(0,F(1,8),0,1))
        # Positive definiteness and P<=K follow by diagonal dominance.
        for matrix in (b, combinations(d,b,-1)):
            for i,row in enumerate(matrix):
                assert row[i]>sum(abs(x) for j,x in enumerate(row) if i!=j)
        P=mult(transpose(V),b,V)
        R=mult(transpose(L),P,L)
        assert mult(KL,R)!=mult(R,KL)
        U=tr(mult(R,R))
        A=mult(transpose(L),P,C,P,L)
        X=tr(A)
        Bsym=combinations(mult(K,J,P),mult(P,J,K))
        # B*=1/2 x^T Bsym x - tr R, verify by Gaussian moments.
        assert tr(mult(Bsym,C))/2==tr(R)
        cov=tr(mult(C,P,C,Bsym))/2
        second=tr(mult(C,Bsym,C,Bsym))/2
        assert cov==X and second==U+tr(mult(KL,A))
        mean_b=((F(-1,2),),(F(1,3),),(F(-1,10),),(1,))
        assert mult(transpose(mean_b),Bsym,mean_b)[0][0]==0
        action_var=tr(mult(C,P,C,P))/2
        residual=mult(transpose(mean_b),P,mean_b)[0][0]**2/F(98)
        conditional=action_var-residual
        assert conditional >= X-second/4 >= U/2
        unreg=tr(mult(diag(F(1,3),F(1,8),F(1,15),0),b,
                       diag(F(1,3),F(1,8),F(1,15),0),b))
        assert 0<=unreg-U<=2*tr(B0)
        if X<unreg:
            failures+=1
    assert failures>0
    return t, failures

def stripe():
    # Scalar two-point sign kernel with a deleted-edge complement.
    # For the single-link predictor the inner product is xi^2/a-D^2.
    count=0
    for a in (0.5,1.,2.,5.):
        p=1/(1+exp(2*a))
        for k in (1,3,5,7):
            odd=sum(factorial(k)/(factorial(j)*factorial(k-j))*
                    factorial(2*j)/(2**j*factorial(j)*a**j)*
                    ((-4)**(k-j)*p if j<k else 1)
                    for j in range(k+1))
            assert odd>=0
            count+=1
    return count

if __name__ == "__main__":
    assert __debug__
    print("Conditional Gaussian identities, false unregularized comparisons", averaged_test())
    print("Odd strip forms", stripe())

