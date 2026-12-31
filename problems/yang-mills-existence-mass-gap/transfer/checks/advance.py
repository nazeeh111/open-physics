"""Proof diagnostics for advance.tex. Run with Python 3.11 or later.
Integer and rational identities are exact. Information checks use decimal
logarithms and the Gaussian comparison uses double precision.
"""
from fractions import Fraction as Q
from decimal import Decimal as R, localcontext
from itertools import product
from math import sinh, sqrt, exp, log
from functools import lru_cache
import json

def check(cond,msg):
    if not cond: raise ArithmeticError(msg)

def mm(A,B):
    return tuple(tuple(sum(u*v for u,v in zip(x,y)) for y in zip(*B)) for x in A)

@lru_cache(None)
def power(A,k):
    if k==0: return tuple(tuple(int(i==j) for j in range(len(A))) for i in range(len(A)))
    if k%2: return mm(A,power(A,k-1))
    t=power(A,k//2)
    return mm(t,t)

def det(K):
    return K[0][0]*K[1][1]-K[0][1]*K[1][0]

def corr2(K):
    # Exact squared maximal correlation in a strictly positive binary pair.
    return Q(det(K)**2, sum(K[0])*sum(K[1])*sum(z[0] for z in K)*sum(z[1] for z in K))

def row_check(K,N,n,initial,signs):
    # Mark f(A,B) on the time interval -1..0, initially reflected at t_0.
    d=1
    Z=sum(power(K,N)[i][i] for i in range(2))
    B=tuple(tuple(K[i][j]*signs[2*i+j] for j in range(2)) for i in range(2))
    def H(t,b):
        top=mm(mm(power(K,b-1),B),power(K,t))
        rest=power(K,N-t-b)
        den=power(K,t+b)
        return sum(Q(top[i][j]**2*rest[i][j],Z*den[i][j]) for i,j in product(range(2),repeat=2))
    def raw(t):
        M=mm(mm(mm(B,power(K,2*t)),tuple(zip(*B))),power(K,N-2*t-2))
        return Q(M[0][0]+M[1][1],Z)
    t=initial+n
    b=N//2-t
    A=[H(initial+j,b) for j in range(n+2)]
    c0,c1=raw(t),raw(t+1)
    check(c0==A[n] and c1==H(t+1,b-1),"antipodal composition")
    u=[x-y for x,y in zip(A,A[1:])]
    check(min(u)>=0 and max(A)<=1 and c0-c1<=u[n],"motion sign")
    hardest=Q(0)
    for j in range(1,n+1):
        k=n-j
        left=power(K,N//2-k-1)
        rho=Q(0)
        for a,w in product(range(2),repeat=2):
            weights=[[left[a][i]*K[i][v]*K[v][w] for v in range(2)] for i in range(2)]
            rho=max(rho,corr2(weights))
            den=power(K,N//2-k+1)[a][w]
            check(den==sum(map(sum,weights)),"boundary law")
        hardest=max(hardest,rho)
        check(u[j]<=rho*(u[j]+u[j-1]),"conditional regression")
    check(hardest<1,"strict contraction")
    if hardest<Q(1,2):
        check(c0-c1<=(hardest/(1-hardest))**n,"iterated bound")
    return hardest, int(c0-c1<u[n]), int(u[0]>0 and u[-1]>0)

def dec(x):
    x=Q(x)
    return R(x.numerator)/R(x.denominator)

def entropy(K,N):
    # Unconditional power in one direction, direct CMI from three walls.
    Z=sum(power(K,N)[i][i] for i in range(2))
    def L(t):
        T,U=power(K,t),power(K,N-t)
        return sum(R(T[i][j]*U[i][j])*R(T[i][j]).ln()
                   for i,j in product(range(2),repeat=2) if T[i][j] and U[i][j])/Z
    ell=[None]+[L(t) for t in range(1,N+1)]
    def near(a,b):
        check(abs(a-b)<R("1e-48"),"log identity")
    def I(j):
        X,Y,W=power(K,j),K,power(K,N-j-1)
        out=R(0)
        for a,b,c in product(range(2),repeat=3):
            w=X[a][b]*Y[b][c]*W[c][a]
            u=Q(X[a][b]*power(K,N)[c][c],
                power(K,j+1)[a][c]*power(K,N-1)[c][b])
            out+=R(w)*dec(u).ln()
        b=out/Z
        near(b,ell[j]-ell[j+1]+ell[N]-ell[N-1])
        return b
    b=[None]+[I(j) for j in range(1,N-1)]
    # KL contraction by integrating the second derivative of the
    # Bernoulli divergence. Maximum all-prior squared correlation for two
    # Bernoulli rows u,v is (sqrt(u(1-v))-sqrt(v(1-u)))^2.
    coeff=R(0)
    for z in range(2):
        u,v=(dec(Q(K[x][1]*K[1][z],power(K,2)[x][z])) for x in range(2))
        a=((u*(1-v)).sqrt()-(v*(1-u)).sqrt())**2
        coeff=max(coeff,a)
        for i in range(1,150):
            p=R(i)/150
            y=(1-p)*u+p*v
            check((u-v)**2*p*(1-p)<=a*y*(1-y)+R('1e-55'),"binary chi-square")
    for i in range(2,N-1):
        check(b[i]>=-R('1e-48') and b[i]<=b[i-1]+R('1e-48'),"monotone CMI")
        check(b[i]*(1-coeff)<=coeff*b[i-1]+R('1e-48'),"entropy recursion")
    return float(coeff),float(b[1]),float(b[N//2])

def gaussian():
    # Triples at fixed near distance and a distant wall. Closed conditional
    # formula checked against independent Gaussian Schur elimination.
    import math
    arr=[]
    for fixed in [True,False]:
        for P in (16,32,64,128,256):
            om=.31 if fixed else sqrt(1+4*math.pi**2)/P
            for k in (0,1,2,3):
                ell=P/2+1-k
                def C(x,y):return exp(-om*abs(x-y))
                def B(x,y):
                    a=exp(-om*ell)
                    return C(x,y)-((C(x,0)-a*C(x,ell))*C(0,y)
                                  +(C(x,ell)-a*C(x,0))*C(ell,y))/(1-a*a)
                x,y=ell-2,ell-1
                sq=B(x,y)**2/(B(x,x)*B(y,y))
                ratio=sinh(om*(ell-2))*sinh(om)/(sinh(om*(ell-1))*sinh(2*om))
                check(abs(sq-ratio)<1e-11 and sq<.5,"bridge")
                if k==1:
                    arr.append((P,fixed,-log(sq/(1-sq))/2))
    check(abs(arr[4][2]-.31)<1e-11 and arr[-1][2]<.03 and
          arr[-2][2]>arr[-1][2],"physical energy")
    return arr

def branches():
    # A reversible three-state countertest. The middle terminal wall
    # has a positive probability while two long-lived branches reach it.
    K=((989,60,1),(60,280,60),(1,60,989))
    for v,e in [((1,0,-1),988),((6,1,6),1000),((1,-12,1),270)]:
        check(all(sum(a*b for a,b in zip(row,v))==e*x for x,row in zip(v,K)),"spectrum")
    # Condition on A=W=middle. The signed functions are centered by reversal.
    L=power(K,20)
    def moment(i,j):
        return sum(L[1][x]*K[x][y]*K[y][1]*(x-1)**i*(y-1)**j
                   for x,y in product(range(3),repeat=2))
    check(moment(0,1)==moment(1,0)==0,"centered")
    sq=Q(moment(1,1)**2,moment(2,0)*moment(0,2))
    check(sq>Q(1,2),"a three-state bridge can exceed the threshold")
    return float(sq)

def main():
    pairs=0; strict=0; positive=0; faithful=0
    numerical=[]
    for K in (((3,1),(1,3)),((5,1),(1,2)),((300,2),(2,3)),((6,5),(5,6)),
              ((1000,1),(1,1000)),((100,1),(1,12)),((1,1),(1,1))):
        check(det(K)>=0,"positive transfer")
        for N in (18,22,34,38):
            for n in (1,2,3,4):
                for initial in (1,2):
                    for signs in product((-1,1),repeat=4):
                        c,s,b=row_check(K,N,n,initial,signs)
                        pairs+=1;strict+=s;positive+=b;faithful+=int(c<Q(1,2))
        numerical.append(entropy(K,34))
    check(positive>0 and strict>0 and faithful>0 and faithful==pairs,("binary cases",positive,strict,faithful,pairs))
    # A bit cannot simply replace the separating wall in the first
    # identity. It can correlate two independent inputs after conditioning.
    cells=[(a,b,a^b) for a,b in product(range(2),repeat=2)]
    check(sum(1 for a,b,c in cells if not c and not a and not b)==1
          and sum(1 for a,b,c in cells if not c and not a and b)==0,"conditioning")
    return dict(exact_rows=pairs,strict_end_replacement=strict,nonzero_losses=positive,
           below_half=faithful,branching_squared=branches(),entropy_coefficient_first_middle=numerical,
           binary_posterior_synergy="conditional information log 2 from independent bits",
           gaussian_effective_mass=gaussian())

if __name__=="__main__":
    with localcontext() as C:
        C.prec=72
        print(json.dumps(main(),indent=2,sort_keys=True))
