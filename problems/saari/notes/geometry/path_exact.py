"""Formal numerator builder for the critical path test."""
from heapq import heapify,heappop,heappush
from math import gcd
from functools import reduce
import sys,time
start=time.monotonic()
def report(*msg):print(round(time.monotonic()-start,1), *msg,flush=True)
class P:
    def __init__(self,D):
        self.d={i:a for i,a in D.items() if a}
    def __add__(self,o):
        U=self.d.copy()
        if isinstance(o,int):U[0]=U.get(0,0)+o
        else:
            for i,a in o.d.items():U[i]=U.get(i,0)+a
        return P(U)
    __radd__=__add__
    def __neg__(self):return P({i:-a for i,a in self.d.items()})
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return o+(-self)
    def __mul__(self,o):
        if isinstance(o,int):return P({i:a*o for i,a in self.d.items()})
        U={}
        for i,a in self.d.items():
            for j,b in o.d.items():U[i+j]=U.get(i+j,0)+a*b
        return P(U)
    __rmul__=__mul__
    def __pow__(self,n):
        if not n:return P({0:1})
        if n==1:return self
        return self*(self**(n-1))
    def diff(self,x):
        h=next(iter(x.d))
        return P({i-h:a*n for i,a in self.d.items() if (n:=(i//h)%256)})
    def div(self,Q):
        t=max(Q.d)
        a=Q.d[t]
        assert abs(a)==1
        U=self.d.copy()
        L=[-j for j in U]
        heapify(L)
        out={}
        while L:
            i=-heappop(L)
            b=U.pop(i,0)
            if not b:continue
            if any((i>>s)%256<(t>>s)%256 for s in (0,8,16,24)):return None
            out[i-t]=a*b
            for k,c in Q.d.items():
                if k==t:continue
                j=i-t+k
                if j not in U:heappush(L,-j)
                U[j]=U.get(j,0)-a*b*c
        return P(out)
    def clean(self):
        d=reduce(gcd,self.d.values())
        return P({i:a//d for i,a in self.d.items()})
    def degrees(self):return tuple(max(i>>s&255 for i in self.d) for s in [24,16,8,0])
    def coeff(self,n):return P({i:a for i,a in self.d.items() if (i>>8&255)==n})
    def __bool__(self):return bool(self.d)
x,y,k,g=[P({1<<s:1})for s in (24,16,8,0)]
mode=int(sys.argv[1]) if len(sys.argv)>1 else 1
assert mode in (0,1)
q=1-y
v=mode-x
M=y*x**3+q*g*v**3
N=y*x**2-q*g*v**2
Z=y*q*M
C=q*M-y*x**3
D=3*y*q*M*N
Rnum=-(4*y*x**3+(-4*q+1-2*y)*M+y*q*(x**3-g*v**3)+4*k*y*q*M)*M
Knum=k*k*D-6*k*C*N
B=6*C*N-2*k*D
def delta(P):
    return D*P.diff(y)+Rnum*P.diff(x)+Knum*P.diff(k)
DN=delta(D)
def binary(P,sgn):
    # start with 1/P^2 where P=x or v
    R=sgn*Rnum
    U=-2*R
    V=D*P*(delta(U)+B*U)-U*(P*DN+3*D*R)
    H=D*P*(delta(V)+2*B*V)-V*(3*P*DN+4*D*R)+12*N*R*D**3*P**5
    # -2*g*v'/H for second binary needs weight g
    if sgn<0:H=H+12*(g-1)*N*R*D**3*P**5
    return H
U=g*v**5*binary(x,1);V=x**5*binary(v,-1)
# denominator g x^5 v^5 D^5
S=U+V; W=y*S-U
E=D*x*v*(delta(W)+2*(B+k*D)*W-D*S) -5*W*(x*v*DN+D*(v-x)*Rnum)
def simple(P):
    for u in (x,v,y,q,g,M,N):
        while (t0:=P.div(u)):
            if mode and u in (x,v,N):raise ArithmeticError("Unexpected factor")
            P=t0
    P=P.clean()
    report("shape",len(P.d),P.degrees())
    return P
E=simple(E)
F=simple(delta(E))
G=simple(delta(F))
def valuations(A):
    D=[]
    for j in range(A.degrees()[2]+1):
        C=A.coeff(j)
        v0=[C.degrees()[0]]
        for h in [x,v,M,N]:
            n=0
            while (r:=C.div(h)):
                C=r;n+=1
            v0.append(n)
        D.append(v0)
    report(D)
    if mode:assert all(d[3]>=j-1 for j,d in enumerate(D))
for T in (E,F,G):valuations(T)
if mode:
    assert [T.degrees() for T in (E,F,G)]==[(27,17,4,9),(32,21,5,11),(37,25,6,13)]
    assert E.div(M) is None
def evalx(A,Y,B,mod):
    return [(i>>24,(i>>8)&255,(v*pow(Y,i>>16&255,mod)*pow(B,i&255,mod))%mod)for i,v in A.d.items()]
def kcoef(A,x,y,g,p):
    a=[0]*(A.degrees()[2]+1)
    for i,j,v in evalx(A,y,g,p):a[j]=(a[j]+v*pow(x,i,p))%p
    return a
def det(P,p):
    n=len(P)
    out=1
    for i in range(n):
        t=next((j for j in range(i,n)if P[j][i]),None)
        if t is None:return 0
        if t!=i:P[t],P[i]=P[i],P[t];out=-out
        out=out*P[i][i]%p
        iv=pow(P[i][i],-1,p)
        for j in range(i+1,n):
            z=P[j][i]*iv%p
            if z:P[j]=[(x-z*y)%p for x,y in zip(P[j],P[i])]
    return out
def resultant(A,B,p):
    a=len(A)-1;b=len(B)-1
    return det([[0]*i+A+[0]*(b-1-i)for i in range(b)]+[[0]*i+B+[0]*(a-1-i)for i in range(a)],p)
def trim(P):
    while P and not P[-1]:P.pop()
    return P
def divmodp(A,B,p):
    A=A[:]
    C=[0]*(len(A)-len(B)+1)
    while A and len(A)>=len(B):
        t=A[-1]*pow(B[-1],-1,p)%p
        j=len(A)-len(B)
        C[j]=t
        for i,b in enumerate(B):A[i+j]=(A[i+j]-t*b)%p
        trim(A)
    return trim(C),A
def gcdp(A,B,p):
    while B:A,B=B,divmodp(A,B,p)[1]
    return [v*pow(A[-1],-1,p)%p for v in A]
def interp(xs,p):
    # Newton forward differences
    A=[0]*len(xs)
    term=[1]
    while xs:
        for i,c in enumerate(term):A[i]=(A[i]+xs[0]*c)%p
        xs=[(b-a)%p for a,b in zip(xs,xs[1:])]
        n=len(term)
        term=[(a-(n-1)*b)*pow(n,-1,p)%p for a,b in zip([0]+term,term+[0])]
    return trim(A)
def tx(A,p):
    D=[[0]*(A.degrees()[0]+1)for j in range(A.degrees()[2]+1)]
    for i,j,t in evalx(A,2,5,p):D[j][i]=(D[j][i]+t)%p
    return D
def rx(A,B,p):
    a=tx(A,p);b=tx(B,p)
    d=(len(a)-1)*(len(b[0])-1)+(len(b)-1)*(len(a[0])-1)
    def vals(q,n):return [sum(v*pow(n,i,p) for i,v in enumerate(row))%p for row in q]
    return interp([resultant(vals(a,i),vals(b,i),p)for i in range(d+1)],p)
p=8191
if mode:
    A=rx(E,F,p);B=rx(E,G,p)
    DD=gcdp(A,B,p)
    report("results",len(A)-1,len(B)-1,len(DD)-1)
    assert (len(A)-1,len(B)-1,len(DD)-1)==(263,310,88)
    for factor,expect in zip([x,v,M,N],[4,4,12,22]):
        r=trim(tx(factor,p)[0]); n=0
        while not divmodp(DD,r,p)[1]:
            DD=divmodp(DD,r,p)[0];n+=1
        assert n==expect
        report("common power",n)
    assert len(DD)==1 and DD[0]!=0
    report("remaining common polynomial",DD)
else:
    z=resultant(kcoef(E,1,2,5,p),kcoef(F,1,2,5,p),p)
    assert z==6189 and E.degrees()[0]==F.degrees()[0]==0
    report("mixed resultant",z)
