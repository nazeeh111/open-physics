"""Adversarial examples and independent matrix calculations for angles.tex.

Standard library, Python 3.11+. Exact arithmetic for the Gaussian constructions,
floating point for the discrete laws, translation limits and Fourier controls.
The small matrices and examples verify no estimate on a Wilson trajectory.
"""
from fractions import Fraction as Q
from itertools import product
from math import asin,atanh,exp,expm1,fsum,hypot,isclose,pi,sin,sqrt,tanh
from random import Random

def need(a,message):
    if not a: raise ArithmeticError(message)

def dot(x,y): return sum(a*b for a,b in zip(x,y,strict=True))
def norm(x): return sqrt(dot(x,x))
def eye(n): return [[Q(int(i==j)) for j in range(n)] for i in range(n)]
def lin(a,v,b,w): return [a*x+b*y for x,y in zip(v,w,strict=True)]
def transpose(m): return list(zip(*m,strict=True))

# Forward neighboring orthogonal changes of basis. Rows are expressed in
# the initial basis. The vertical columns move first to last.
def gaussian(t):
    m,n=len(t),len(t[0])
    q=eye(m+n)
    for j in range(n):
        for i in reversed(range(m)):
            u,v=q[i],q[m+j]
            r,s=t[i][j]
            q[i],q[m+j]=lin(s,u,-r,v),lin(r,u,s,v)
    return q

# Inverse scattering on two boundaries. Rows move in descending order.
def transfer(t):
    m,n=len(t),len(t[0])
    q=eye(m+n)
    for i in reversed(range(m)):
        for j in reversed(range(n)):
            u,v=q[i],q[m+j]
            r,s=t[i][j]
            q[i],q[m+j]=lin(1/s,u,r/s,v),lin(r/s,u,1/s,v)
    return q

def residual(v,previous):
    for u in previous: v=lin(1,v,-dot(v,u)/dot(u,u),u)
    return v

def exact(t):
    m,n=len(t),len(t[0])
    w=gaussian(t)
    Id=eye(m+n)
    x=Id[:m]
    y=w[m:]
    need([[dot(v,u) for u in w] for v in w]==Id,"orthogonal update")
    # Reconstruct the signed partials directly from the joint law.
    for i,j in product(range(m),range(n)):
        v=[]
        for f in x[:i]+y[:j]: v.append(residual(f,v))
        a,b=residual(x[i],v),residual(y[j],v)
        r,s=t[i][j]
        need(dot(a,a)>0 and dot(b,b)>0,"singular")
        need(dot(a,b)>=0 and dot(a,b)**2==r*r*dot(a,a)*dot(b,b),"prefix partial")
    T=transfer(t)
    J=[1]*m+[-1]*n
    for i,u in enumerate(T):
        for j,v in enumerate(T):
            need(dot([a*b for a,b in zip(u,J)],v)==int(i==j)*J[i],"signature")
    L=[v[:m] for v in T[:m]]
    K=[v[:m] for v in T[m:]]
    M=[v[m:] for v in T[m:]]
    W=[v[:m] for v in y]
    need([[dot(r,c) for c in transpose(L)] for r in W]==K,"K != W L")
    # The signed residual of a linear observable L u is exactly u.
    need([[dot(v[:m],c) for c in transpose(L)] for v in w[:m]]==eye(m),"inverse")
    for i,j in product(range(n),repeat=2):
        need(dot(M[i],M[j])==int(i==j)+dot(K[i],K[j]),"vertical norm")
    return m*n

def tuples():
    rng=Random(8099)
    parts=[(Q(a,c),Q(b,c)) for a,b,c in [(0,1,1),(3,4,5),(5,12,13),(7,24,25),(8,15,17)]]
    cnt=hits=0
    for m,n in [(1,1),(1,5),(5,1),(2,2),(3,2),(3,4),(5,4)]:
        for rep in range(8):
            t=[[parts[rep] if rep<2 else rng.choice(parts) for _ in range(n)] for _ in range(m)]
            hits+=exact(t)
            cnt+=1
    print("Gaussian rational constructions",cnt,"signed partials checked",hits)

def biggest(matrix):
    # Power iteration is a lower bound. It is conservative when verifying
    # our proposed upper estimate against a sampled finite example.
    M=transpose(matrix)
    x=[1/sqrt(len(M))]*len(M)
    for _ in range(240):
        y=[dot(v,x) for v in matrix]
        z=[dot(v,y) for v in M]
        s=norm(z)
        if s<1e-28: break
        x=[q/s for q in z]
    return norm([dot(v,x) for v in matrix])

def discrete(law,m,n,scale):
    # X,Y are bit strings. Collect the conditional 2 by 2 tables without
    # using the global covariance or any martingale increments.
    xs=sorted({x for x,y in law})
    ys=sorted({y for x,y in law})
    ux=[sum(law[x,y] for y in ys) for x in xs]
    vy=[sum(law[x,y] for x in xs) for y in ys]
    t=[[0]*n for _ in range(m)]
    err=[[0]*n for _ in range(m)]
    for i,j in product(range(m),range(n)):
        tab={}
        for (x,y),p in law.items():
            row=tab.setdefault((x[:i],y[:j]),[0.]*4)
            row[2*x[i]+y[j]]+=p
        diag=[]
        for a,b,c,d in tab.values():
            if not (w:=a+b+c+d): continue
            h=sqrt((a+b)*(c+d)*(a+c)*(b+d))
            diag.append((abs(a*d-b*c),h,w))
        rho=max((det/r if r else 0) for det,r,w in diag)*scale
        if rho>=1-1e-12: return rho,None
        err[i][j]=sum(4*max(0,det-rho*r)/w for det,r,w in diag)
        t[i][j]=(rho,sqrt(1-rho**2))
    K=[v[:m] for v in transfer(t)[m:]]
    k=biggest(K)
    q=k/hypot(1,k)
    A=sum(2*err[i][j]/t[i][j][1]**2 for i,j in product(range(m),range(n)))
    p=(1+q*q)/2
    limit=p*(1-p)*(k+hypot(1,k))**2*A/(p-(1-p)*k*k)
    if scale==1:
        W=[[(law[x,y]-u*v)/sqrt(u*v) for y,v in zip(ys,vy)] for x,u in zip(xs,ux)]
        need(biggest(W)<=q+2e-10,"finite law contraction")
    # Direct evaluation including all corner tests and ternary tables for m=2.
    choices=(-1,0,1) if m==2 else (-1,1)
    ct=0
    for f in product(choices,repeat=len(xs)):
        avg=dot(f,ux)
        total=sum(u*(a-avg)**2 for u,a in zip(ux,f))
        prediction=sum(sum((a-avg)*law[x,y] for x,a in zip(xs,f))**2/v for y,v in zip(ys,vy))
        residual2=max(0,total-prediction)
        need(sqrt(prediction)<=k*sqrt(residual2)+(k+hypot(1,k))*sqrt(A)+1e-10,"quadrature")
        need(prediction-p*total<=limit+1e-10,"bounded defect")
        ct+=1
    return q,ct

def laws():
    rng=Random(20982)
    count=0
    for m,n in [(2,2),(2,3),(3,2),(3,3)]:
        for _ in range(9):
            d={(x,y):rng.randrange(2,25) for x,y in product(product((0,1),repeat=m),product((0,1),repeat=n))}
            w=sum(d.values())
            for scale in (1,.99999998,.95,.5,0):
                q,cnt=discrete({k:v/w for k,v in d.items()},m,n,scale)
                count+=cnt
    print("Non-Gaussian conditional regression checks",count)
    xor={(x,y):int(sum(x+y)%2==0)/8 for x,y in product(product((0,1),repeat=2),repeat=2)}
    for i,j in product(range(2),repeat=2):
        need(sum(p for (x,y),p in xor.items() if x[i]==y[j])==.5,"parity marginal")
    need(discrete(xor,2,2,1)==(1.,None),"hidden parity")
    pert={k:(1-2e-5)*p+2e-5/16 for k,p in xor.items()}
    need(abs(discrete(pert,2,2,1)[0]-.99998)<1e-10,"noisy parity")
    # A rare binary row carries correlation one while the bounded cost goes
    # to zero. The squared error coefficient 2 in a single cell is necessary.
    for n in range(2,27):
        delta=Q(1,2**n)
        need(4*delta*(1-delta)<4*delta,"rare sign")
    r=Q(1,2)
    for j in range(3,16):
        t=r+Q(1,10**j)
        eps=(t-r)*t
        ratio=(t*t-r*r)/eps
        need(ratio>2-Q(1,10**(j-1)),"coefficient")
    print("Parity, noisy parity, rare rows and sharp covariance coefficient verified")

def grid(N,ts,reverse):
    # Lower bound by testing one particular input. Do not compute any
    # singular vector. The upper bound in the paper is analytic.
    h,v=[1.]*N,[0.]*N
    for i in reversed(range(N)):
        for k in sorted(ts,reverse=not reverse):
            j=i+k
            if not 0<=j<N: continue
            t=ts[k]
            s=sqrt(1-t*t)
            h[i],v[j]=(h[i]+t*v[j])/s,(v[j]+t*h[i])/s
    u=norm(v)/sqrt(N)
    return u/hypot(1,u)

def order():
    for ts in [{0:.5,1:.5},{-1:.02,0:.28,3:.57},{-2:.43,0:.37,1:.17,3:.13}]:
        targets=[sin(min(pi/2,sum(asin(t) for t in ts.values()))),tanh(sum(atanh(t) for t in ts.values()))]
        result=[]
        for reverse in (False,True):
            y=[grid(N,ts,reverse) for N in (32,512,8192)]
            upper=targets[int(reverse)]
            need(0<y[0]<y[1]<y[2]<=upper+1e-11,"displacement limit")
            need(upper-y[-1]<.0006,"finite layer remainder")
            result.append(round(y[-1],7))
        print("Spatial orders",result,"limiting bounds",[round(z,7) for z in targets])
    q=grid(128,{0:.82,1:.82},False)
    need(q>1-1e-10,"supercritical angles")

def gaussian_circle():
    d=1.
    for P in (4,8,16):
        for a in (1.,.5,.25):
            N=int(P/a)
            L=H=(P-d)/2
            modes=[4/a**2*sin(pi*k/N)**2 for k in range(N)]
            value=fsum(1/expm1(d*sqrt(P**-2+u+v+w))
                       for u,v,w in product(modes,repeat=3))/N**3
            need(value<=2*a**3,"Fourier sum")
            x,y,z=exp(-L/P),exp(-d/P),exp(-H/P)
            q11=1/(1-x*x)+y*y/(1-y*y)
            q22=1/(1-z*z)+y*y/(1-y*y)
            b=y/(1-y*y)
            det=q11*q22-b*b
            need(isclose(b/det,y*(1-x*x)*(1-z*z)/(1-(x*y*z)**2),abs_tol=1e-13),"bridge cross")
            need(isclose(q22/det,(1-x*x)*(1-y*y*z*z)/(1-(x*y*z)**2),abs_tol=1e-13),"bridge diagonal")
    def zero(P):
        return exp(-d/P)*(1-exp(-(P-d)/P))/(1-exp(-(P+d)/P))
    need(zero(10**6)>.999997,"massless mode")
    print("Gaussian circle zero-mode correlations",[round(zero(P),8) for P in [16,500,10**6]])

if __name__=="__main__":
    tuples()
    laws()
    order()
    gaussian_circle()

