"""Projective no-solution test for a zero star at infinity.
Pure Python 3.11+. No third-party packages or floating arithmetic.
Replays the quotient-ring calculation described in surface-star.md.
"""
from itertools import product, permutations
from math import comb,prod
from functools import lru_cache
import sys
BITS=13
p=(1<<BITS)-1
assert all(p%i for i in range(2,1+int(p**0.5)))
def inv(x): return pow(x%p,-1,p)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def tr(A): return sum(A[i][i] for i in range(len(A)))
def trans(A):return list(zip(*A))
def mul(A,B):return [[dot(row,col) for col in trans(B)]for row in A]
def scale(k,A):return [[x*k for x in row] for row in A]
def plus(A,B):return [[x+y for x,y in zip(r,s)]for r,s in zip(A,B)]
def rem(A):return [[x%p for x in row]for row in A]
def vector(A,x):return [dot(row,x)for row in A]
def eye(n):return [[int(i==j)for j in range(n)]for i in range(n)]
def diag(x):return [[e*t for t in row]for e,row in zip(x,eye(len(x)))]
def gauss(A,n):
    A=rem(A)
    r=0
    piv=[]
    for c in range(n):
        j=next((j for j in range(r,len(A)) if A[j][c]),None)
        if j is None:continue
        A[r],A[j]=A[j],A[r]
        z=inv(A[r][c])
        A[r]=[v*z%p for v in A[r]]
        for i in range(len(A)):
            if i!=r:
                k=A[i][c]
                if k:
                    A[i]=[(v-k*w)%p for v,w in zip(A[i],A[r])]
        piv.append(c)
        r+=1
    return A,piv
def inverse(A):
    n=len(A)
    T,P=gauss([list(a)+b for a,b in zip(A,eye(n))],n)
    assert len(P)==n
    return [r[n:] for r in T]
def determinant(A):
    n=len(A)
    return sum((-1)**sum(i<j and ix[i]>ix[j]for i in range(n)for j in range(n))*prod(A[i][ix[i]]for i in range(n))for ix in permutations(range(n)))%p
def mono(c,j):
    return tuple(int(i==j)for i in range(c))

def initial(m,h):
    m0,*w=m
    T=[[(w[i]*int(i==j)-w[i]*w[j]*inv(sum(m)))%p for j in range(3)]for i in range(3)]
    c=-(T[0][1]+T[0][2]*h)*inv(T[1][2])%p
    G=[[0,1,h],[1,0,c],[h,c,0]]
    Ginv=inverse(G)
    a=-(T[0][1]+T[0][2]*h)*inv(T[0][1]+T[1][2]*c)%p
    def V(x,y,z,t):
        K=[[0,x,y],[-x,0,z],[-y,-z,0]]
        return plus(diag([t,a*t,0]),mul(Ginv,K))
    def evaluations(v):
        A=V(*v)
        H=mul(G,A)
        Q=mul(trans(A),H)
        q1=tr(mul(T,Q))
        q2=tr(mul(mul(T,G),mul(T,Q)))-tr(mul(mul(T,H),mul(T,H)))
        return [q1%p,q2%p]
    basis=eye(4)
    C=[evaluations(u)for u in basis]
    Ls=[]
    for b in range(2):
        Ls.append([[(evaluations([x+y for x,y in zip(basis[i],basis[j])])[b]-C[i][b]-C[j][b])%p for j in range(4)]for i in range(4)])
    return G,T,V,Ls
def coefficients(Ls):
    # det(hQ1+Q2) has degree at most four, via exact interpolation.
    A=[[pow(r,j,p) for j in range(5)]for r in range(5)]
    y=[determinant(plus(scale(r,Ls[0]),Ls[1])) for r in range(5)]
    return [v%p for v in vector(inverse(A),y)]
def diagonalize(Ls):
    f=coefficients(Ls)
    roots=[h for h in range(p) if sum(a*pow(h,j,p)for j,a in enumerate(f))%p==0]
    if len(roots)!=4:return None
    rows=[]
    for r in roots:
        Q,piv=gauss(plus(scale(r,Ls[0]),Ls[1]),4)
        assert len(piv)==3
        k=next(i for i in range(4)if i not in piv)
        v=[int(i==k)for i in range(4)]
        for i,j in enumerate(piv):v[j]=-Q[i][k]%p
        rows.append(v)
    assert determinant(rows)
    ds=[]
    for A in Ls:
        B=rem(mul(rows,mul(A,trans(rows))))
        assert all(not B[i][j] for i in range(4)for j in range(4)if i!=j)
        ds.append([B[i][i]for i in range(4)])
    R=gauss(ds,2)[0]
    reduction=[[-v%p for v in row[2:]]for row in R]
    return trans(rows),reduction,roots

# Ring in four homogeneous variables with the first two squares eliminated.
@lru_cache(maxsize=None)
def reduce_power(i,j):
    terms={(0,0):1}
    for k,n in enumerate([i//2,j//2]):
        for _ in range(n):
            new={}
            for (x,y),c in terms.items():
                for (a,b),v in zip([(2,0),(0,2)],RED[k]):
                    key=(x+a,y+b)
                    new[key]=(new.get(key,0)+c*v)%p
            terms=new
    return [(i%2,j%2,x,y,v)for (x,y),v in terms.items()]

def const(c):
    return c if isinstance(c,Poly)else Poly({(0,0,0,0):c})
class Poly:
    def __init__(self,D):
        self.d={k:x%p for k,x in D.items()if x%p}
    def __add__(self,other):
        o=const(other)
        R=self.d.copy()
        for k,v in o.d.items():R[k]=R.get(k,0)+v
        return Poly(R)
    __radd__=__add__
    def __neg__(self):return Poly({k:-v for k,v in self.d.items()})
    def __sub__(self,other):return self+(-other)
    def __rsub__(self,other):return -self+other
    def __mul__(self,other):
        if type(other)==int:return Poly({k:v*other for k,v in self.d.items()})
        R={}
        for (a,b,c,d),v in self.d.items():
            for (e,f,g,h),w in other.d.items():
                for i,j,x,y,s in reduce_power(a+e,b+f):
                    key=(i,j,x+c+g,y+d+h)
                    R[key]=R.get(key,0)+v*w*s
        return Poly(R)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        if n==0:return const(1)
        if n==1:return self
        a=self**(n//2)
        return a*a if not n%2 else a*a*self
    def degree(self):
        d={sum(k)for k in self.d}
        assert len(d)==1
        return d.pop()
    def __bool__(self):return bool(self.d)
def vecvars():
    return [Poly({mono(4,i):1})for i in range(4)]
def spray(m,G,V):
    # U columns are edge vectors, in the initial basis G. Taylor coefficients.
    m0,*M=m
    U=[eye(3),V]
    Gs=[]
    fs=[]
    L=[]
    for r in range(4):
        g=scale(0,G)
        R=scale(0,G)
        for i in range(r+1):
            j=r-i
            g=plus(g,mul(trans(U[i]),mul(G,U[j])))
            R=plus(R,scale((i+1)*(j+1),mul(trans(U[i+1]),mul(G,U[j+1]))))
        assert all(not g[i][i] for i in range(3))
        Gs.append(g)
        if r==0:
            H=inverse([[g[i][j]*M[j]for j in range(3)]for i in range(3)])
        rhs=[R[i][i]-sum(Gs[k][i][j]*M[j]*fs[r-k][j]for k in range(1,r+1)for j in range(3))for i in range(3)]
        f=vector(H,rhs)
        fs.append(f)
        L.append([[(m0*int(i==j)+M[i])*f[i] for j in range(3)]for i in range(3)])
        acc=scale(0,G)
        for i in range(r+1):
            acc=plus(acc,mul(U[i],L[r-i]))
        U.append(scale(-inv((r+1)*(r+2)),acc))
    return fs[0],fs[1],[2*a for a in fs[2]],[6*a for a in fs[3]]
def mons(d):
    return [(i,j,k,d-i-j-k)for i,j in product([0,1],repeat=2)for k in range(d-i-j+1)]
def pack(x):return sum(v<<(i*2*BITS)for i,v in enumerate(x))
def rank(rows,n):
    # Binary lane arithmetic: p=2**BITS-1. A product-sum is below 2**(2*BITS).
    mask=pack([p]*n)
    def fold(r):
        r=(r&mask)+((r>>BITS)&mask)
        return (r&mask)+((r>>BITS)&mask)
    piv={}
    for r in rows:
        while r:
            v=r&p
            i=0
            # zero can also be encoded by p
            while v==p or v==0:
                if not r:break
                r>>=2*BITS;i+=1;v=r&p
            if not r:break
            # Only the first pass uses this search. Subsequent passes
            # advance the absolute column separately.
            while r:
                v=r&p
                if v!=0 and v!=p:
                    if i not in piv:
                        piv[i]=fold(r*inv(v))
                        break
                    r=fold(r+(p-v)*piv[i])
                r>>=2*BITS;i+=1
            break
    return len(piv)
def check(A,B,label):
    d1,d2=A.degree(),B.degree()
    deg=d1+d2+1
    keys=mons(deg)
    pos={x:i for i,x in enumerate(keys)}
    def rows():
        for P in [A,B]:
            for m in mons(deg-P.degree()):
                Q=P*Poly({m:1})
                yield sum(v<<(2*BITS*pos[k])for k,v in Q.d.items())
    r=rank(rows(),len(keys))
    print(label,"degrees",d1,d2,"quotient rank",r,"of",len(keys),flush=True)
    return len(keys)-r
def cube_top(fs,M):
    f,g,h,k=fs
    u=[M[i]**3*f[i] for i in range(3)]
    v=[M[i]**3*g[i] for i in range(3)]
    return sum(u)**3-27*prod(u),3*sum(u)**2*sum(v)-27*sum(v[i]*u[(i+1)%3]*u[(i+2)%3]for i in range(3))

def reduce_radical(terms,f):
    out={}
    for e,q in terms:
        w=prod(a**(u//3) for a,u in zip(f,e))
        key=tuple(u%3 for u in e)
        out[key]=out.get(key,0)+w*q
    return {u:v for u,v in out.items()if v}
def mul_rad(A,B,f):
    return reduce_radical([(tuple(a+b for a,b in zip(x,y)),v*w)for x,v in A.items()for y,w in B.items()],f)
def norm(A,f):
    for _ in range(2):
        fs=f[:-1]
        H=[{k[:-1]:v for k,v in A.items()if k[-1]==i}for i in range(3)]
        B=[]
        for i in range(3):
            T=mul_rad(H[i],mul_rad(H[i],H[i],fs),fs)
            B.extend((k,v*f[-1]**i)for k,v in T.items())
        T=mul_rad(H[0],mul_rad(H[1],H[2],fs),fs)
        B.extend((k,-3*v*f[-1])for k,v in T.items())
        A=reduce_radical(B,fs);f=fs
    assert list(A)==[(0,)],list(A)
    return A[(0,)]
def unit_top(fs,M):
    f,g,h,k=fs
    # beta' etc with denominators beta^2, beta^5, beta^8
    R=[M,
       [M[i]*g[i]*inv(3)for i in range(3)],
       [M[i]*(3*h[i]*f[i]-2*g[i]**2)*inv(9)for i in range(3)],
       [M[i]*(9*k[i]*f[i]**2-18*g[i]*h[i]*f[i]+10*g[i]**3)*inv(27)for i in range(3)]]
    out=[]
    for j,d in [(2,7*inv(4)),(3,5*inv(2))]:
        terms=[]
        for a,b,coef in [(0,j,1),(1,j-1,-d)]:
            for i,l in product(range(3),repeat=2):
                e=[3*j-1]*3
                e[i]+=1-3*a
                e[l]+=1-3*b
                terms.append((e,R[a][i]*R[b][l]*coef))
        A=reduce_radical(terms,f)
        out.append(norm(A,f))
    return out

if __name__=="__main__":
    mass=(2,3,5,7)
    for t in range(2,100):
        G,T,V,Ls=initial(mass,t)
        prepared=diagonalize(Ls)
        if prepared:break
    assert prepared
    change,RED,roots=prepared
    print("prime",p,"mass",mass,"Gram",G,"pencil",roots,"reduction",RED,flush=True)
    K=V(*vector(change,vecvars()))
    assert not tr(mul(T,mul(trans(K),mul(G,K))))
    Y=mul(G,K)
    assert not tr(mul(mul(T,G),mul(T,mul(trans(K),Y))))-tr(mul(mul(T,Y),mul(T,Y)))
    fs=spray(mass,G,K)
    errors=[]
    for i in range(3):
        errors.append(check(fs[0][i],fs[1][i],"inactive "+str(i)))
    errors.append(check(*cube_top(fs,mass[1:]),"all vanish"))
    errors.append(check(*unit_top(fs,mass[1:]),"all units"))
    assert not any(errors),errors
