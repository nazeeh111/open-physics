"""Certified first and second area variations of a quadratic triangular patch.

The search for quadrature nodes is not trusted. Tiny exact polynomial defects,
a Bernstein enclosure and a scalar binomial remainder certify all moments.
"""
from model import *
from math import comb, pi,cos
from decimal import Decimal,localcontext
UNIT=10**64
ROUND=10**55
EPS=F(1,10**39)
def degree(k):return (k>>9)+(k%512)
def bern_bound(A,d):
    assert all(degree(k)<=d for k in A)
    values=[]
    for a,b,c in exps(d):
        v=0
        for k,x in A.items():
            i=k>>9;j=k%512
            if i<=b and j<=c:v+=F(x*comb(b,i)*comb(c,j),comb(d,i)*comb(d-i,j))
        values.append(v)
    return min(values),max(values)

@lru_cache(None)
def rule(n):
    T=[]
    with localcontext() as ctx:
        ctx.prec=80
        for i in range((n+1)//2):
            z=Decimal(cos(pi*(i+.75)/(n+.5)))
            for step in range(16):
                a,b=Decimal(1),z
                for k in range(2,n+1):a,b=b,((2*k-1)*z*b-(k-1)*a)/k
                der=n*(a-z*b)/(1-z*z)
                y=z-b/der
                if abs(y-z)<Decimal('1e-73'):break
                z=y
            w=round(UNIT/((1-z*z)*der**2))
            u=round(UNIT*(1-z)/2); T.append((u,w))
            if 2*i+1<n:T.append((UNIT-u,w))
    # Recheck in the nonnegative Bernstein basis. At each rounded recurrence
    # step the componentwise error grows by at most one unit in the last place.
    d=2*n-1
    assert len(T)==n and all(0<=u<=UNIT and w>0 for u,w in T)
    s=sum(w for u,w in T)
    assert s<2*UNIT
    L=[0]*(d+1)
    for u,w in T:
        v=[UNIT]
        for _ in range(d):
            v=[((UNIT-u)*x+u*y)//UNIT for x,y in zip(v+[0],[0]+v)]
        for i,x in enumerate(v):L[i]+=x*w
    err=sum(abs(F(x,UNIT**2)-F(1,d+1)) for x in L)+F((d+1)*d*s,UNIT**2)
    assert err<F(1,10**55)
    return T
def certified_moments(H,Q):
    """All monomials u^i v^j, i+j<=8 against (H/Q^4)^(-3/2).
    Each result has absolute error below EPS, proved by the assertions.
    """
    a,b=bern_bound(H,4);a/=Q**4;b/=Q**4
    assert a>F(1,1000) and b<1
    rho=(b-a)/(b+a)
    assert rho<F(1,2)
    k=1
    # (a+b)/2 > 1/1000, its power -3/2 < 10^5.
    while 10**5*(k+2)*rho**(k+1)/(1-rho)**2>EPS/10:k+=1
    # Use degree 4*k+8 on a triangle and a Duffy factor (1-x).
    n=2*k+5
    assert n<=400
    R=rule(n)
    # The sum of absolute Bernstein coefficients weighted by their basis
    # functions is bounded by 10^5/(1-rho)^2 < 4*10^5. Tensor rule
    # error <= 3*10^-55 times that. Total tail error <= 3*EPS/10.
    assert 3*F(4*10**5,10**55)<EPS/10 and 9*n*n*F(1,ROUND)<EPS/10
    mon={idx(t):0 for t in exps(8)}
    # Compute a rigorously downward-rounded result at each rational point.
    # u=U/UNIT, v=(UNIT-U)*Y/UNIT^2.
    D=UNIT
    scaledH=[(l>>9,l%512,c*D**(8-(l>>9)-2*(l%512))) for l,c in H.items() if c]
    c0=ROUND**2*D**18*Q**12
    for U,w in R:
        b=D-U
        if not b:continue
        A=[U**k for k in range(5)]
        for Y,m in R:
            V=b*Y
            B=[V**k for k in range(5)]
            h=sum(c*A[i]*B[j] for i,j,c in scaledH)
            # weight = w*m*b / D^3,   H/Q^4 = h / (D^8 Q^4).
            z=isqrt((c0*(w*m*b)**2)//(h*h*h))
            for i in range(9):
                s=z
                for j in range(9-i):
                    mon[512*i+j]+=s
                    s=(s*V)//(D*D)
                z=(z*U)//D
    return mon,n
def derive(P,k):
    step=512 if k==0 else 1
    return {l-step:(l//512 if k==0 else l%512)*c for l,c in P.items() if (l//512 if k==0 else l%512)}
def vprod(A,B):
    return [combine([(1,prod(A[i],B[j])),(-1,prod(A[j],B[i]))]) for i,j in ((1,2),(2,0),(0,1))]
def vadd(A,B):
    return [combine([(1,a),(1,b)]) for a,b in zip(A,B)]
def simplex(P):
    return sum((F(z*fac(l>>9)*fac(l%512),fac(2+degree(l))) for l,z in P.items() if z),F(0))
# C,A,B,CA,AB,BC Lagrange functions.
LAM=[{0:1,512:-1,1:-1},{512:1},{1:1}]
PHI=[combine([(2,prod(x,x)),(-1,x)]) for x in LAM]+[combine([(4,prod(LAM[i],LAM[j]))]) for i,j in [(0,1),(1,2),(2,0)]]
MODES=[[p if i==j else {} for i in range(3)] for p in PHI for j in range(3)]
DU,DV=([[derive(x,d) for x in h] for h in MODES] for d in (0,1))
def raw(X):
    Q=lcm(*(x.denominator for v in X for x in v))
    P=[combine((int(h[l]*Q),a) for h,a in zip(X,PHI)) for l in range(3)]
    u,v=([derive(x,d) for x in P] for d in (0,1))
    J=vprod(u,v)
    return Q,P,u,v,J
def volume(X):
    Q,P,u,v,J=raw(X)
    return simplex(pair(P,J))/(3*Q**3)
def integrate_patch(X,N):
    Q,P,u,v,J=raw(X)
    H=pair(J,J)
    # Prove orientation of the cones to both sites.
    b1=bern_bound(pair(P,J),4)[0]
    b2=bern_bound(pair([combine([(1,{0:Q*n}),(-2,x)]) for n,x in zip(N,P)],J),4)[0]
    assert min(b1,b2)>Q**3*F(1,100)
    moments,n=certified_moments(H,Q)
    def val(T,d):
        assert sum(abs(x) for x in T.values())*EPS<F(Q**d,10**31)
        return F(sum(z*moments[l] for l,z in T.items() if z),ROUND*Q**d)
    area=val(prod(H,H),8)
    B=[vadd(vprod(a,v),vprod(u,b)) for a,b in zip(DU,DV)]
    D=[pair(b,J) for b in B]
    G=[val(prod(x,H),7) for x in D]
    W=[simplex(pair(w,J))/Q**2 for w in MODES]
    V=simplex(pair(P,J))/(3*Q**3)
    A=[[0]*18 for _ in range(18)];K=[[0]*18 for _ in range(18)]
    for a,b in combinations_with_diag18:
        R=vadd(vprod(DU[a],DV[b]),vprod(DU[b],DV[a]))
        L=combine([(1,pair(B[a],B[b])),(1,pair(J,R))])
        Z=combine([(1,prod(H,L)),(-1,prod(D[a],D[b]))])
        A[a][b]=A[b][a]=val(Z,6)
        K[a][b]=K[b][a]=(simplex(pair(MODES[a],B[b]))+simplex(pair(MODES[b],B[a])))/(2*Q)
    assert all(type(t) in (int,F) for row in [[area,V],G,W,*A,*K] for t in row)
    return area,V,G,W,A,K,n
combinations_with_diag18=[(i,j) for i in range(18) for j in range(i,18)]
def data(model,z,trace=False):
    out=[]
    for idx,tag in enumerate(model.reps):
        X=model.positions(tag,z)
        y=integrate_patch(X,tag[1])
        out.append(y)
        if trace: print('patch',idx,'order',y[-1],'area',float(y[0]),flush=True)
    return out
if __name__=='__main__':
    m=Model()
    z=[F(str(k)) for k in json.loads(Path('.scratch/qstart.json').read_text())]
    T=data(m,z,True)
    print('S',float(sum(w*y[0] for w,y in zip(m.mult,T))/4))
