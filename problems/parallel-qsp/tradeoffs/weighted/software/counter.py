"""Exact checks for the orientation counterexample for the ordinary balanced product."""
from fractions import Fraction as Q
from math import factorial, comb


def require(x):
    if not x:
        raise ArithmeticError("failed certificate")


def exp_bounds(x):
    # x>=0. Bound the positive tail of the exponential series.
    t = Q(1)
    s = t
    for j in range(1,64):
        t *= x/j
        s += t
    require(0 <= x < 64)
    return s, s+t*x/(64-x)


def finite():
    d,q,m,k,B = 64,512,31,1,Q(1008436,10**6)
    n,p = d*q,m+k
    b,N = B/(1+B),n-p
    require(2*p==d and n==32768 and N==32736)
    # Integer comparisons in (counter:product), after clearing B^N.
    require(5*(N+1)*B.numerator**N*factorial(m)*b.numerator**m
            < (2*N*b.denominator)**m*B.denominator**N)
    require(Q(N,N+1)**N<Q(2,5))
    require(B**(q+1)<8*q)
    e0,e1=exp_bounds(Q(1))
    require(8*b>(1+e1)*B**2 and 8>e1*(1+B))
    require(exp_bounds(Q(368,100))[1] < Q(5*(N+1),8*q))
    cost = Q(368,100)+(d-m+1)*q*((B-1)-(B-1)**2/2)
    require(cost>Q(1499,10))
    require(exp_bounds(Q(832,100))[0]>4100)
    T=Q(932,100)
    cap = d/(1-Q(1,2*q))*(T/4+1/(16*(T-1)))
    require(cap < Q(14975,100))
    print("degree",n,"common copies",N,"left markers",m,"right markers",k)
    print("rational B",B,"b",b)
    print("strict upper for oriented log",cap,"<149.75")
    print("strict lower for counterexample log",cost,">149.9")

    # Compare all weighted scalar competitors to this exact rational lower bound.
    from check import UNIT, read, verify, winner
    from pathlib import Path
    data = read(Path(__file__).with_name("records")/"d64q512.json")
    require((data["d"],data["q"])==(d,q))
    candidates=[row[0] for row in verify(data)]
    best, (lo, high) = winner(candidates)
    require(best==30 and len(candidates)==32)
    lower = Q(5*(N+1),8*q)*B**((d-m+1)*q)
    ratio = lower * UNIT / high
    require(ratio > Q(1925,1000))
    print("unoriented lower over oriented upper in millionths",int(ratio*10**6))

    # Finer check. The actual b-scaled roots are algebraic but the shifted
    # polynomial is rational. Expand in increasing powers of u, verify the
    # orthogonality and rotation identity, and isolate every marker by grids.
    c=[0]*(m+1)
    for j in range(m+1):
        base=comb(2*N+m,j)*comb(m,j)
        for ell in range(j,m+1):
            c[ell]+=base*comb(m-j,ell-j)*(-1)**(m-ell)
    def J(u):
        w=Q(0)
        for ck in reversed(c):
            w=w*u+ck
        return w
    require(c[0]==(-1)**m and c[m]==comb(2*N+2*m,m))
    for j in range(m):
        # Remove the positive factor beta(j+1,2N+1) from the integral.
        s=Q(0)
        v=Q(1)
        for ell,a in enumerate(c):
            s+=a*v
            v*=Q(j+ell+1,j+ell+2*N+2)
        require(s==0)
    for j in range(m+1):
        u=Q(j,m+1)
        diagonal=sum((-1)**k*comb(m,k)*comb(2*N+m,k)*u**k*(1-u)**(m-k)
                     for k in range(m+1))
        require(diagonal==(-1)**m*J(u))
    require(J(1/b)>=(2*N/b)**m/factorial(m))

    # Sturm-like recurrence at grid points avoids ill-conditioning. Here
    # sign changes of J itself already suffice once we count all m changes.
    def sign(u,v):
        y=c[-1]
        scale=1
        for a in reversed(c[:-1]):
            scale*=v
            y=y*u+a*scale
        return 1 if y>0 else (-1 if y<0 else 0)
    v=128*N
    count=0
    prev=sign(0,v)
    for j in range(1,128*(2*m+1)):
        cur=sign(j,v)
        if cur and cur!=prev:
            count+=1
            prev=cur
    require(count==m)
    print("orthogonality rows",m,"rotation checks",m+1,"isolated roots",count)


if __name__=="__main__":
    finite()
