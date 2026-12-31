"""Exact polynomial-patch proof of a Kelvin upper bound, using only Python's standard library.

The witness encodes eight representative fans. Controls are in units 1/scale
relative to the first site. A rational interior correction enforces exact volumes.
"""
from exact import *
from math import factorial as fac,lcm
import json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def exps(d):return [(d-i-j,i,j) for i in range(d+1) for j in range(d+1-i)]
def split(p,n):
    T=[]
    for i in range(n):
        for j in range(n-i):
            def r(a,b):return [n-a-b,a,b]
            T.append([r(i,j),r(i+1,j),r(i,j+1)])
            if i+j+1<n:T.append([r(i+1,j+1),r(i,j+1),r(i+1,j)])
    return [[tuple(dot(x,y) for y in zip(*t)) for x in exps(p)] for t in T]
def sign(p,s):
    return (-1)**sum(p[a]>p[b] for a,b in combinations(range(3),2))*s[0]*s[1]*s[2]
def ortho(g,x):
    p,s,_=g
    return tuple(s[k]*x[p[k]] for k in range(3))
def move(g,tag):
    x,N,A,B=tag
    def face(T):return tuple(sorted(ortho(g,v) for v in T))
    a,b=face(A),face(B)
    if sign(*g[:2])<0:a,b=b,a
    return O[g[2][O.index(x)]],ortho(g,N),a,b
def reverse(tag):
    x,N,A,B=tag
    def rev(T):return tuple(sorted(sub(v,N) for v in T))
    return tuple((a+b)%4 for a,b in zip(x,N)),tuple(-v for v in N),rev(B),rev(A)
@lru_cache(None)
def skeleton():
    """Lifted oriented fan labels and a rational, combinatorially identical reference map."""
    fans={}
    for i in REP:
        T,cycles=diagram(i); c=sites(i)
        def name(tr):return tuple(sorted(c[j][1] for j in (*tr,0)))
        t=F(63,50)
        for j,cy in enumerate(cycles,1):
            V=[coords(i,u,t) for u in cy];C=tuple(sum(col)/len(cy) for col in zip(*V))
            for a,b,x,y in zip(cy,cy[1:]+cy[:1],V,V[1:]+V[:1]):
                tag=O[i],c[j][1],name(a),name(b)
                for g in GROUP:
                    z=move(g,tag);v=[ortho(g,r) for r in (C,x,y)]
                    if sign(*g[:2])<0:v=[v[0],v[2],v[1]]
                    assert z not in fans or fans[z]==v
                    fans[z]=v
    assert len(fans)==552 and all(reverse(k) in fans for k in fans)
    return fans
def unwrap(z):
    x,N,A,B=z
    return tuple(x),tuple(N),tuple(map(tuple,A)),tuple(map(tuple,B))
def build(path):
    a=json.loads(Path(path).read_text())
    p,n,q=[a[k] for k in ['degree','subdivisions','scale']]
    assert all(type(d)==int and d>0 for d in (p,n,q)) and p>=3 and q%4==0
    K=exps(p*n);entries=[];used=set()
    for tag,v in a['fans']:
        z=unwrap(tag)
        assert z in skeleton() and z not in used
        assert z[0] in O[:2] or reverse(z)[0] not in O[:2]
        assert len(v)==len(K) and all(len(x)==3 and all(type(y)==int for y in x) for x in v)
        o={move(g,z) for g in GROUP}
        o.update([reverse(t) for t in o])
        assert not used&o and len(o)%2==0
        used.update(o)
        entries.append((z,len(o)//2,dict(zip(K,map(tuple,v)))))
    assert used==set(skeleton()) and sum(u[1] for u in entries)==276
    return p,n,q,entries
def glue(p,n,q,entries,tolerance=0):
    """Identify all controls on common edges, in one common lift. Use integer reference keys."""
    sk=skeleton()
    m=lcm(*(v.denominator for V in sk.values() for r in V for v in r),2)
    r=m*p*n
    knots={};dev=0
    for tag,mult,P in entries:
        for g in GROUP:
            target=move(g,tag)
            x=target[0]
            C,A,B=[tuple(int(v*m) for v in u) for u in sk[target]]
            if sign(*g[:2])<0:A,B=B,A
            for (c,a,b),V in P.items():
                Y=ortho(g,V)
                ref=tuple(c*w+a*t+b*u+v*(r//2) for w,t,u,v in zip(C,A,B,x))
                key=tuple(v%(2*r) for v in ref)
                y=tuple(w+v*(q//2)-2*q*(l//(2*r)) for w,v,l in zip(Y,x,ref))
                if key in knots:
                    dev=max(dev,*map(abs,sub(y,knots[key])))
                else:knots[key]=y
    assert len(knots)==46+92*(p*n-1)+54+276*(p*n-1)+276*(p*n-1)*(p*n-2)//2
    assert dev<=tolerance, ('distinct control values at same seam',dev)
    return len(knots)
# Integer homogeneous polynomials in the three barycentric coordinates.
# Degree is separate. The key stores the last two exponents in base 512.
def idx(t):return (t[1]<<9)+t[2]
def multi(t):return fac(sum(t))//(fac(t[0])*fac(t[1])*fac(t[2]))
def prod(A,B):
    R={}
    for a,x in A.items():
        if x:
            for b,y in B.items():
                k=a+b;R[k]=R.get(k,0)+x*y
    return R
def combine(P):
    R={}
    for k,A in P:incr(R,A,k)
    return R
def pair(A,B):return combine((1,prod(x,y)) for x,y in zip(A,B))
@lru_cache(None)
def moments(d):
    assert d<512
    return {idx(t):fac(t[0])*fac(t[1])*fac(t[2]) for t in exps(d)}
def integrate(d,A):
    M=moments(d)
    return F(sum(x*M[k] for k,x in A.items()),fac(d+2))
def geom(p,u):
    B=dict(zip(exps(p),u,strict=True))
    P=[{idx(t):multi(t)*v[k] for t,v in B.items()} for k in range(3)]
    e=exps(p-1)
    def der(d,k):
        def v(t,j):return B[tuple(a+(l==j) for l,a in enumerate(t))][k]
        return {idx(t):p*multi(t)*(v(t,d)-v(t,0)) for t in e}
    U,V=([der(d,k) for k in range(3)] for d in (1,2))
    J=[combine([(1,prod(U[i],V[j])),(-1,prod(U[j],V[i]))]) for i,j in [(1,2),(2,0),(0,1)]]
    return P,J
def vol(p,Q,U):
    P,J=geom(p,U)
    return integrate(3*p-2,pair(P,J))/(3*Q**3)
def fix(p,n,q,entries):
    # One internal control per 12:14 fan, on just the center-side little triangle.
    first=split(p,n)[0]
    dotkey=(p*n-2,1,1)
    assert sum(dotkey in f for f in split(p,n))==1
    v=d=0
    for tag,m,P in entries:
        if tag[0] not in O[:2]:continue
        for f in split(p,n):
            v+=m*vol(p,q,[P[k] for k in f])
        U=[P[k] for k in first]
        R=[tuple(a+int(k==dotkey)*b for a,b in zip(P[k],tag[1])) for k in first]
        d+=m*(vol(p,q,R)-vol(p,q,U))
    assert d>0
    shift=(2-v)/d
    assert abs(shift)<q/1000000
    T=[];Q=q*shift.denominator
    for tag,m,P in entries:
        if tag[0] in O[:2]:
            R={u:tuple(x*shift.denominator+int(u==dotkey)*y*shift.numerator for x,y in zip(X,tag[1])) for u,X in P.items()}
            T.append((tag,m,R,Q))
        else:T.append((tag,m,P,q))
    return T,shift/q
def bounds(d,P):
    values=[F(P.get(idx(t),0),multi(t)) for t in exps(d)]
    return min(values),max(values)
def cone(p,X,J,q,N):
    # The two cone triple products are X.J and (N/2-X).J.
    Xb=[bounds(p,u) for u in X]; Jb=[bounds(2*p-2,u) for u in J]
    out=[]
    for sgn in [1,-1]:
        off=0 if sgn==1 else q//2
        out.append(sum(min((a*sgn+w*off)*b for a in r for b in t) for r,t,w in zip(Xb,Jb,N)))
    assert min(out)>0
    return min(out)/q**3
@lru_cache(None)
def lag(d):
    # Lagrange basis, with common denominator d!.
    M=[]
    for t in exps(d):
        B={0:multi(t)}
        for a,k in enumerate(t):
            for v in range(k):
                B=prod(B,{u:(d if a==j else 0)-v for j,u in enumerate([0,512,1])})
        M.append(B)
    return M
@lru_cache(None)
def evaluation(k,d):
    return [{idx(t):a**t[0]*b**t[1]*c**t[2] for t in exps(k)} for a,b,c in exps(d)]
def approx(k,J,q,d):
    # Interpolate a positive scalar and a vector, only as auxiliary test polynomials.
    # The proof uses their coefficients and polynomial identities, not interpolation error estimates.
    m=10**18;D=m*fac(d)
    sample=[[],[],[],[]]
    for E in evaluation(k,d):
        w=[sum(E[t]*v for t,v in a.items()) for a in J]
        norm2=dot(w,w)
        assert norm2>0
        sample[0].append(isqrt(norm2*m*m)//(q*q*d**k))
        for i,z in enumerate(w):
            sample[i+1].append((1 if z>=0 else -1)*isqrt(z*z*m*m//norm2))
    L,*U=[combine(zip(Y,lag(d))) for Y in sample]
    return L,U,D
def diff_sq(A,k,Q,B,d,D):
    return integrate(2*k,prod(A,A))/Q**2+integrate(2*d,prod(B,B))/D**2-2*integrate(k+d,prod(A,B))/(Q*D)
def magnitude(p,J,q,d):
    k=2*p-2
    L,U,D=approx(k,J,q,d)
    lmin=bounds(d,L)[0]/D
    assert lmin>0
    T=integrate(k+d,pair(J,U))/(q*q*D)+(integrate(d,L)/D-integrate(3*d,prod(L,pair(U,U)))/D**3)/2
    upper=sum(diff_sq(A,k,q*q,prod(L,b),2*d,D*D) for A,b in zip(J,U))/(2*lmin)
    lower=diff_sq(pair(J,J),2*k,q**4,prod(L,L),2*d,D*D)/(2*lmin**3)
    assert upper>=0 and lower>=0
    return T-lower,T+upper
def certify(path,d=6):
    p,n,q,entries=build(path)
    print('degree',p,'refinement',n,'fans',len(entries),flush=True)
    count=glue(p,n,q,entries)
    print('glued controls',count,flush=True)
    T,shift=fix(p,n,q,entries)
    print('rational shift',shift,flush=True)
    lo=hi=v=0; cm=1
    B=10**18
    for z,m,P,Q in T:
        for f in split(p,n):
            X,J=geom(p,[P[k] for k in f])
            if z[0] in O[:2]:v+=m*integrate(3*p-2,pair(X,J))/(3*Q**3)
            cm=min(cm,cone(p,X,J,Q,z[1]))
            l,h=magnitude(p,J,Q,d)
            lo+=m*(l*B//1);hi-=m*((-h*B)//1)
    assert v==2
    print('V12 sum',v,'V14 sum by covering',8-v,'both cone triple products exceed',cm*10**9//1,'/ 10^9',flush=True)
    print('exact mean area enclosure',lo,'/',4*B,hi,'/',4*B,flush=True)
    print('outward decimals %.0f to %.0f in 1e-14'%(lo//40000,-((-hi)//40000)),flush=True)
    return F(lo,4*B),F(hi,4*B)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not disable assertions')
    certify(sys.argv[1] if len(sys.argv)>1 else ROOT/'results'/'fans64.json',int(sys.argv[2]) if len(sys.argv)>2 else 8)
