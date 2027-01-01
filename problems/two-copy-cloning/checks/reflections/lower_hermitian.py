#!/usr/bin/env python3
"""Exact upper checks near the second exchange of maximizers.

The two contacts on the upper ellipse boundary use the real rank-one
comparison. Interior signs use independent integer Bernstein tests.
No external package. Usage: python3 -IB lower_hermitian.py
"""
from math import comb,lcm
from itertools import product
from functools import lru_cache
from fractions import Fraction as Q

class P:
    def __init__(self,c):
        self.c={i:k for i,k in c.items() if k}
    @staticmethod
    def of(x):
        return x if isinstance(x,P) else P({(0,0,0,0,0):x})
    def __add__(self,z):
        c=self.c.copy()
        for k,t in P.of(z).c.items(): c[k]=c.get(k,0)+t
        return P(c)
    __radd__=__add__
    def __neg__(self):
        return P({k:-v for k,v in self.c.items()})
    def __sub__(self,z):
        return self+(-z)
    def __rsub__(self,z):
        return z+(-self)
    def __mul__(self,z):
        c={}
        zz=P.of(z).c.items()
        for (i,j,k,l,x),t in self.c.items():
            for (I,J,K,L,X),v in zz:
                m=(i+I,j+J,k+K,l+L,x+X)
                c[m]=c.get(m,0)+t*v
        return P(c)
    __rmul__=__mul__
    def __pow__(self,n):
        t=P.of(1)
        for _ in range(n): t=t*self
        return t

def tests():
    a,b,r,y,F=[P({tuple(int(i==j) for i in range(5)):1}) for j in range(5)]
    N=1+r*r
    D=y*N+4
    E=y*N+4*r*r
    K=y*N*N+16*r*r
    L=y*N*N+4*(1-r*r)**2
    K3=(y+4)*N*N
    S=F
    T=1
    alpha=b+r
    beta=1+r*a
    ip=3-a*a
    im=3-b*b
    Fp,Fm=2*S-T*ip,2*S-T*im
    W=4*N*N*K
    nu=4*S*N*N*K-K*(alpha+r*beta)**2-y*N*N*(alpha-r*beta)**2
    for index in range(2):
        G=(1-a*b)**2
        C=12*Fp+(G if index==0 else 0)
        P0=12*Fm+(G if index==1 else 0)
        U=2*D*C-12*y*beta**2
        V=2*E*P0-12*y*alpha**2
        bigL=y*r*r*C*W
        bigM=y*P0*W
        M0=ip*bigL*V+im*bigM*U
        trace=4*nu*U*V-M0
        H=4*(nu*U)*(nu*V)-2*nu*M0+G*bigL*bigM
        yield "trace"+str(index),trace,0
        yield "even"+str(index),H,0
    # (+,+,-) with both complementary squares replaced by upper bounds
    Y=(r*alpha+beta)**2
    Z=(r*alpha-beta)**2
    c=4*S*D*E*L*K3-y*T*(Y*D*E*K3+Z*D*E*L+ip*D*L*K3+r*r*im*E*L*K3)
    yield "odd axis",c,0
    gamma=a*a+b*b+4*a*b-10
    for comp in range(3):
        I=6*ip-(gamma if comp==1 else 0)
        J=6*im-(gamma if comp==2 else 0)
        # Actual I,J denominators are 12. Actual leading diagonal slacks
        # are u/(48*E*T), v/(48*D*T). Last one is z/(48*E*D*L*T).
        u=48*E*S-T*(2*E*J+12*y*alpha**2)
        v=48*D*S-T*(2*D*I+12*y*beta**2)
        z=48*E*D*L*S-y*T*(2*D*L*I+2*r*r*E*L*J+12*E*D*Y)
        m=u*v-4*T*T*E*D*I*J
        h=(m*z-24*y*y*T*T*L*(alpha**2*I*v*D+beta**2*r*r*J*u*E)
           -96*y*y*T**3*r*alpha*beta*I*J*E*D*L)
        # 64*12^3/(8*12*12)=96. For the two square terms the factor
        # is 64*12^3/(8*12*48)=24.
        yield "diag"+str(comp),u,comp+1
        yield "minor"+str(comp),m,comp+1
        yield "det"+str(comp),h,comp+1

def derivative(p,index):
    out={}
    for powers,x in p.c.items():
        if powers[index]:
            t=list(powers)
            t[index]-=1
            out[tuple(t)]=x*powers[index]
    return P(out)

def lengths(deg):
    n=1
    for h in deg: n*=h+1
    return n

def transform(data,deg,axis,rows):
    n=deg[axis]
    stride=lengths(deg[axis+1:])
    group=(n+1)*stride
    out=[0]*len(data)
    for start in range(0,len(data),group):
        for k,row in enumerate(rows):
            dst=start+k*stride
            for i,h in row:
                src=start+i*stride
                if h==1:
                    for j in range(stride):out[dst+j]+=data[src+j]
                else:
                    for j in range(stride):out[dst+j]+=h*data[src+j]
    return out

def bern(p,box):
    deg=tuple(map(max,zip(*p.c)))
    data=[p.c.get(k,0) for k in product(*(range(n+1) for n in deg))]
    for axis,n in enumerate(deg):
        a,b,d=box[axis]
        cm=lcm(*(comb(n,k) for k in range(n+1)))
        W=[]
        for j in range(n+1):
            row=[]
            for i in range(n+1):
                c=sum(comb(i,h)*a**(i-h)*b**h*comb(n-i,j-h)
                      for h in range(max(0,j+i-n),min(i,j)+1))
                if c: row.append((i,c*d**(n-i)*(cm//comb(n,j))))
            W.append(row)
        data=transform(data,deg,axis,W)
    return data,deg

@lru_cache(None)
def half(n,t):
    return [[(i,(1<<(n-j))*comb(j,i)) for i in range(j+1)] for j in range(n+1)] if not t else [
        [(i,(1<<j)*comb(n-j,i-j)) for i in range(j,n+1)] for j in range(n+1)]

def reject(box,comp):
    left,right=zip(*box)
    a,b=left[:2];e,f=right[:2]
    if 8-3*a*a-3*b*b+2*e*f<0:return True
    if comp==1 and a*a+b*b+4*a*b>10:return True
    if comp in (2,3) and e*e+f*f+4*e*f<10:return True
    return False


# Y and trial F enclosed separately.
YB=(15570062224817,15570062224819,10**13)
FB=(15878544561157,15878544561158,10**13)
capa=(0,1732051,10**6)
main=[capa,capa,(0,1,1)]
boxes=[[(574,650,1000),(1720000,1732051,10**6),(90,175,1000)],
       [(14,25,100),(165,174,100),(80,96,100)]]

def lower(p):
    Y=max(i[3] for i in p.c)
    F=max(i[4] for i in p.c)
    x={}
    for (a,b,r,j,k),v in p.c.items():
        m=v<0
        n=v*YB[m]**j*FB[m]**k*YB[-1]**(Y-j)*FB[-1]**(F-k)
        key=(a,b,r)
        x[key]=x.get(key,0)+n
    return P(x)

def drop(B,comp):
    (a,A),(b,B),(r,R)=B
    # If the largest possible ellipse score is negative, discard.
    if a>3*b:
        u,v=a,min(B,a/3)
    elif b>3*a:
        u,v=min(A,b/3),b
    else:
        u,v=a,b
    if 8-3*u*u-3*v*v+2*u*v<0:return True
    if comp==1 and a*a+b*b+4*a*b>10:return True
    if comp in (2,3) and A*A+B*B+4*A*B<10:return True
    return False

def verify(tag,p,comp,box):
    a,deg=bern(lower(p),box)
    counter=[0,0,0,0]
    def walk(data,B,depth):
        counter[3]=max(depth,counter[3])
        if comp>=0 and drop(B,comp):
            counter[1]+=1
            return
        if tag.startswith("even") and any(all(i*d>=lo and j*d<=hi for (i,j),(lo,hi,d) in zip(B,collar)) for collar in boxes):
            counter[2]+=1
            return
        if min(data)>0:
            counter[0]+=1
            return
        if depth>=62:
            raise ArithmeticError((tag,[(float(i),float(j)) for i,j in B]))
        axis=depth%3
        z=(B[axis][0]+B[axis][1])/2
        for t in (0,1):
            child=B.copy()
            child[axis]=(z,B[axis][1]) if t else (B[axis][0],z)
            vals=transform(data,deg,axis,half(deg[axis],t))
            walk(vals,child,depth+1)
    walk(a,[(Q(x,d),Q(z,d)) for x,z,d in box],0)
    print(tag,deg,len(p.c),counter,flush=True)

def run():
    import sys
    good=True
    for name,v,k in tests():
        if sys.argv[1:] and name not in sys.argv[1:]: continue
        if name.startswith("even"):
            for i,box in enumerate(boxes):
                try:verify("collar"+name[-1]+str(i),-derivative(v,1),-1,box)
                except ArithmeticError as e:print(e,flush=True);good=False
        try: verify(name,v,k,main)
        except ArithmeticError as e:print(e,flush=True);good=False
    if not good:raise ArithmeticError("Unresolved interval")
if __name__=='__main__':
    run()
