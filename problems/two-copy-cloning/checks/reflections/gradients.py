"""Prune the high common-gradient case, with four exact interval variables.

Inputs use one fixed denominator. Every internal quotient is rounded outwards
by integer division. There are no decimal constants, or floating point calls.
"""
from math import isqrt

Q = 1 << 40
Q2,Q3,Q4,Q5 = Q**2,Q**3,Q**4,Q**5

def ceildiv(a,b):
    return -((-a)//b)

def up_root(n):
    return 1+isqrt(n-1) if n else 0

def side(n,d,m,M,v,lower,upper,common):
    """n is an upper bound, d a lower bound, [m,M] bounds 1-1/h.
    v is the lower endpoint of r on the large side, 1 on the small side.
    max(0, lower) and max(0, upper) enclose the positive part of B.
    """
    low,high=Q-M,Q-m
    # A nonnegative lower estimate also supplies the sign of B.
    B=max(0,min(upper,ceildiv(M*n,Q)-d))
    den=(Q-ceildiv(min(M*high,Q2//4)*n,Q2)
         +2*low*d//Q + (Q+low)*d*d//(high*n))
    if lower>=0:
        pref=max(0,Q-Q3*(low+d)**2//(Q2-low*lower)**2)
    else:
        pref=ceildiv((Q2-low*low)*(Q2-d*d),Q3)
    # The first bound applies when the local signed lambda is nonpositive.
    small=3*den>4*pref
    always=3*den*Q2>4*pref*(Q+common)**2
    ell=v*v*m*(Q2-high*B)*d//(Q2*(Q2*d+high*high*B)) if d else 0
    return small,always,ell

def prune(box,j):
    r,R,w,W,a,A,b,B=box
    x,X=w*r*r,W*R*R
    N,H=Q2+r*r,Q2+R*R
    if 5*x>2*Q*N or 8*Q2+2*A*B<3*(a*a+b*b):
        return 1
    loss=max(0,Q2-A*B,a*b-Q2)**2//(12*Q3)
    Loss=ceildiv(max(Q2-a*b,A*B-Q2)**2,12*Q3)
    dA,DA,dB,DB=(loss,Loss,0,0) if not j else (0,0,loss,Loss)
    if a*a+dA*Q>3*Q2 or b*b+dB*Q>3*Q2:
        return 1
    u=x//N
    e=Q*x//(Q*N+x)
    E=min(ceildiv(2*Q,7),ceildiv(Q*X,Q*H+X))
    t,T=e*e//(3*Q),ceildiv(E*E,3*Q)
    s,S=3*Q+e+t,3*Q+E+T
    m1,M1=Q4//(Q3+X),ceildiv(Q4,Q3+x)
    m2,M2=Q2//(Q+W),ceildiv(Q2,Q+w)
    # Exact maxima in r of (1+r A)^2/(1+r^2) and (r+B)^2/(1+r^2).
    p=max(r,min(A,R))
    n1=ceildiv((Q2+p*A)**2,(Q2+p*p)*s)
    if r*B>=Q2:
        n2=ceildiv(Q2*(r+B)**2,N*s)
    elif R*B<=Q2:
        n2=ceildiv(Q2*(R+B)**2,H*s)
    else:
        n2=ceildiv(Q2+B*B,s)
    v1=max(0,Q*a-R*E,r*e-Q*A)
    v2=max(0,b-ceildiv(Q2*W*R,Q*N+x),Q2*w*r//(Q*H+X)-B)
    d1=Q*(t+dA+(Q+u)*m1*v1*v1//Q5)//S
    d2=Q*(t+dB+(Q+u)*m2*v2*v2//Q3)//S
    if d1>Q or d2>Q:
        return 1
    # B uses (r-a)^2/(1+r^2) or (1-r b)^2/(1+r^2).
    y1=Q*max(0,r-A,a-R)**2//H
    Y1=ceildiv(Q*max(R-a,A-r)**2,N)
    y2=max(0,Q2-R*B,r*b-Q2)**2//(Q*H)
    Y2=ceildiv(max(Q2-r*b,R*B-Q2)**2,Q*N)
    lower1=Q*(Q-Y1-E-T-DA)//S
    lower2=Q*(Q-Y2-E-T-DB)//S
    upper1=ceildiv(Q*(Q-y1-e-t-dA),s)
    upper2=ceildiv(Q*(Q-y2-e-t-dB),s)
    common=ceildiv(W*R*M1*M2*up_root(n1*n2),Q4)
    c1,h1,l1=side(n1,d1,m1,M1,r,lower1,upper1,common)
    c2,h2,l2=side(n2,d2,m2,M2,Q,lower2,upper2,common)
    if h1 or h2 or (c1 and c2):
        return 2
    v=ceildiv(R*M1*up_root(n1*Q),Q2)+ceildiv(M2*up_root(n2*Q),Q)
    if v*v<(m1+m2)*(l1+l2):
        return 3
    return 0

def exhaust(j):
    counts=[0]*4
    depth=0
    stack=[((0,Q,0,4*Q,0,7*Q//4,0,7*Q//4),0)]
    while stack:
        box,d=stack.pop()
        depth=max(depth,d)
        c=prune(box,j)
        counts[c]+=1
        if c: continue
        i=2*(d%4)
        mid=(box[i]+box[i+1])//2
        if d>=80 or mid in box[i:i+2]:
            raise ValueError((j,box))
        stack.append((box[:i]+(mid,)+box[i+1:],d+1))
        stack.append((box[:i+1]+(mid,)+box[i+2:],d+1))
    if sum(counts[1:]) != counts[0]+1:
        raise ArithmeticError("incomplete split tree")
    print(j,"splits,excluded,small gradient,strict trial",counts,"max depth",depth)

if __name__=="__main__":
    for j in (0,1):
        exhaust(j)
