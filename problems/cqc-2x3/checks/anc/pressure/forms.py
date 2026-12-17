"""Real quadratic forms for the three-matrix trace bound. Standard library only."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as pairs, permutations, product
from math import comb, factorial, lcm

I, X, Z = (1,0,0,1), (0,1,1,0), (1,0,0,-1)
D = (1,-1)
R = range(3)
TYPES = tuple(product(range(2), repeat=2))
BLOCKS = (0,)
G = tuple(permutations(R))
N = 18


def require(ok, what):
    if not ok:
        raise ValueError(what)


def mul(A,B):
    a,b,c,d = A
    h,i,j,k = B
    return a*h+b*j, a*i+b*k, c*h+d*j, c*i+d*k


def power(A,k):
    return I if k == 0 else mul(A,power(A,k-1))


def nvar(m):
    require(m==0,"real symmetric block")
    return 6


def basis(m,i):
    """Real symmetric matrix basis in the rephased R coordinates."""
    j,k = (i+1)%3,(i+2)%3
    if i<3:
        return [int(s==t==i) for s,t in product(R,repeat=2)]
    return [int((s,t)==(j,k))+int((s,t)==(k,j)) for s,t in product(R,repeat=2)]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


@lru_cache(None)
def coeffs(m):
    t = [basis(m,i) for i in range(nvar(m))]
    proj = [[1]*9, [3*int(i==j)-1 for i,j in product(R,repeat=2)]]
    # a[s][r][i][j] = 9 (P_s T_i P_r)_{kl}, j=3*k+l
    a = [[[sum(proj[s][3*k+u]*v[3*u+w]*proj[r][3*w+l]
               for u,w in product(R,repeat=2)) for k,l in product(R,repeat=2)]
             for v in t] for s,r in TYPES]
    return t,a


def sends(p,i):
    t,h = divmod(i,6)
    return 6*(t-t%3+p[t%3])+h-h%3+p[h%3]


def pair(i,j):
    return (i,j) if i<=j else (j,i)


@lru_cache(None)
def key(m,i,j):
    return (m,*min(pair(sends(p,i),sends(p,j)) for p in G))


@lru_cache(None)
def labels():
    return tuple(sorted({key(m,i,j) for m in BLOCKS
                         for i,j in pairs(range(nvar(m)*6),2)}))


@lru_cache(None)
def ids():
    return {s:k for k,s in enumerate(labels())}


def zero():
    return [0]*len(labels())


def mat(v,m):
    n=6*nvar(m)
    return [[v[ids()[key(m,i,j)]] for j in range(n)] for i in range(n)]


@lru_cache(None)
def transform():
    answer=[]
    for m,i,j in labels():
        t,a = coeffs(m)
        s,i=divmod(i,6)
        r,j=divmod(j,6)
        u,v=i//3,j//3
        k=3*(i%3)+j%3
        w=dot(t[s],t[r]) if i==j else 0
        f=[(x,y,u,v,a[x][s][k]*a[y][r][k]) for x,y in product(range(4),repeat=2)
           if a[x][s][k] and a[y][r][k]]
        answer.append((w,tuple(f)))
    return tuple(answer)


def form(values,base):
    return [(27*base*w-sum(d*values[x,y,u,v] for x,y,u,v,d in f))/81
            for w,f in transform()]


def constraint(monomials):
    """The sum of the S3 images of the symmetric Gram for twice a quadratic."""
    # For a monomial X_i X_j with distinct variables the entry is 1.
    # Entry multiplicities from permutations are retained.
    v=zero()
    for m,i,j,c in monomials:
        a=ids()[key(m,i,j)]
        s=mult()[a]
        v[a]+=c*(12//s)
    return v


@lru_cache(None)
def mult():
    return tuple(len({z for p in G for z in ((sends(p,i),sends(p,j)),(sends(p,j),sends(p,i)))})
                 for m,i,j in labels())


def relations():
    for m in BLOCKS:
        t,_=coeffs(m)
        b=range(len(t))
        for r,s in combinations(b,2):
            for i,j in combinations(range(6),2):
                yield constraint([(m,6*r+i,6*s+j,1),(m,6*r+j,6*s+i,-1)])
        for i,j in pairs(range(6),2):
            def center(r,s):
                p,q=t[r],t[s]
                return 2*sum(sum(p[h::3])*sum(q[h::3]) for h in R)-3*dot(p,q)
            yield constraint([(m,6*r+i,6*s+j,center(r,s)) for r,s in product(b,repeat=2)])
        for r,s in pairs(b,2):
            for k in (1,2):
                yield constraint([(m,6*r+i+j,6*s+i+j,h)
                                  for i,h in ((0,1),(k,-1)) for j in (0,3)])


def angle():
    # Sum_j (T*T)_jj c_j d_j and Sum_j (T*T)_jj d_j^2
    f,g=zero(),zero()
    for a,(m,i,j) in enumerate(labels()):
        t,_=coeffs(m)
        r,k=divmod(i,6)
        s,l=divmod(j,6)
        if k%3!=l%3:
            continue
        p=dot(t[r][k%3::3],t[s][k%3::3])
        if (k<3)!=(l<3):
            f[a]=Q(p,2)
        elif k>=3:
            g[a]=p
    return f,g


@lru_cache(None)
def nullspace():
    # Pick independent integer nulls. Completeness is unnecessary.
    p=1000003
    basis={}
    vectors=[]
    for v in relations():
        if not any(v):
            continue
        a=list(v)
        for i in range(len(v)):
            if not a[i]%p:
                continue
            if i not in basis:
                h=pow(int(a[i]),-1,p)
                basis[i]=[(y*h)%p for y in a]
                vectors.append(v)
                break
            h=a[i]%p
            a=[(y-h*z)%p for y,z in zip(a,basis[i])]
    return vectors


def start():
    # At a=0 the Gram is the sum of graph edge squares.
    out=zero()
    for a,(m,i,j) in enumerate(labels()):
        t,k=divmod(i,6)
        u,l=divmod(j,6)
        if t!=u or t<3 or k//3!=l//3:
            continue
        s=(t+1)%3
        h=(t+2)%3
        out[a]=(int(k%3==s)-int(k%3==h))*(int(l%3==s)-int(l%3==h))
    return out


def frame(m):
    """18 times the three mutually orthogonal projections L_0,L_1,L_2."""
    n=6*nvar(m)
    A,B,C=([[] for _ in range(n)] for _ in range(3))
    E=mat(start(),m)
    for i,j in product(range(n),repeat=2):
        t,k=divmod(i,6)
        u,l=divmod(j,6)
        z=0
        if k<3 and l<3:
            z=6*int(t==u)-(3*int(t%3==u%3)-1)*(-1 if (t<3)!=(u<3) else 1)
        a=9*E[i][j]
        for block,v in ((A,a),(B,18*int(i==j)-a-z),(C,z)):
            if v:
                block[i].append((j,v))
    return A,B,C


@lru_cache(None)
def split():
    # F_w(M)=sum_{i+j=w} L_i M L_j as exact sparse maps on orbit entries.
    res=[[{} for _ in labels()] for _ in range(5)]
    H=[frame(m) for m in BLOCKS]
    for n,(m,i,j) in enumerate(labels()):
        for r,s in product(R,repeat=2):
            a=res[r+s][n]
            for k,b in H[m][r][i]:
                for l,c in H[m][s][j]:
                    h=ids()[key(m,k,l)]
                    a[h]=a.get(h,0)+b*c
    return tuple(tuple(tuple((k,b) for k,b in a.items() if b) for a in f) for f in res)


def apply(f,v):
    return [sum(t*v[k] for k,t in row) for row in f]


def kappa(n):
    # signed moments of (it) under the density pi/(2(1+cosh(pi t)))
    v=[Q(1)]
    for i in range(1,n+1):
        v.append(-sum((comb(i,j)*v[j]/(i-j+1) for j in range(i-2,-1,-2)),Q(0)))
    return v


def elementary(j,n,h):
    # log(I+a (X+Z)) + log(I+2ja Z) - log(I+a Z), X eigenbasis.
    L=[(0,0,0,0)]
    for k in range(1,n+1):
        b=(-1)**(k+1)*(h**k//(4*k))
        L.append(tuple(b*(x+((2*j)**k-1)*z) for x,z in zip(power((1,1,1,-1),k),power(X,k))))
    # integer polynomials in it, with the a^m coefficients multiplied by m! h^m
    y=[[[0]*4 for _ in range(i+1)] for i in range(n+1)]
    p=[I]+[(0,0,0,0)]*n
    for k in range(n+1):
        for i in range(k,n+1):
            if not any(p[i]):
                continue
            t=factorial(i)//factorial(k)
            for l in range(k+1):
                b=t*comb(k,l)
                y[i][l]=[r+b*s for r,s in zip(y[i][l],p[i])]
        p=[tuple(sum(ts) for ts in zip(*(mul(p[i-r],L[r]) for r in range(1,i-k+1))))
           if i>k else (0,0,0,0) for i in range(n+1)]
    return y


def block_series(A,B,n):
    out=[]
    for k in range(n+1):
        a=[[0]*4 for _ in range(k+1)]
        for i in range(k+1):
            f=comb(k,i)
            for u,U in enumerate(A[i]):
                for v,V in enumerate(B[k-i]):
                    b=f*(-1)**v
                    a[u+v]=[x+b*y for x,y in zip(a[u+v],mul(U,V))]
        out.append(a)
    return out


def spin_series(n):
    h=4*lcm(*range(1,n+1))
    e=[elementary(j,n,h) for j in (1,0)]
    K=[block_series(e[r],e[s],n) for r,s in TYPES]
    tm=kappa(n)
    m=lcm(*(t.denominator for t in tm))
    w=[int(m*t) for t in tm]
    den=[2*m*factorial(k)*h**k for k in range(n+1)]
    out=[{} for _ in range(n+1)]
    for r,s in pairs(range(4),2):
        b=[]
        for k in range(n+1):
            g=[0]*4
            for i in range(k+1):
                f=comb(k,i)
                for u,U in enumerate(K[r][i]):
                    for v in range(u%2,k-i+1,2):
                        V=K[s][k-i][v]
                        c=f*w[u+v]*(-1)**v
                        for j in range(4):
                            g[j]+=c*U[j]*V[j]
            b.append(g)
        # Insert V_j=c_j+(sign-a)d_j/sqrt(1-a^2).
        for t,u in TYPES:
            d=t+u
            p=[Q(0)]*(n+1)
            for k in range(n+1):
                for j,v in enumerate(b[k]):
                    y=Q(v,den[k])
                    l,h=D[j//2],D[j%2]
                    p[k]+=y*(l if t else 1)*(h if u else 1)
                    if d and k<n:
                        p[k+1]-=y*(l+h if d==2 else 1)
                    if d==2 and k<n-1:
                        p[k+2]+=y
            for k in range(n+1):
                if d==0:
                    a=p[k]
                elif d==1:
                    a=sum(p[k-2*i]*Q(comb(2*i,i),4**i) for i in range(k//2+1))
                else:
                    a=sum(p[k::-2])
                out[k][r,s,t,u]=out[k][s,r,t,u]=a
    return out


def small(n=N):
    a=spin_series(n)
    v=[form(p,Q(int(i==0))) for i,p in enumerate(a)]
    require(not any(v[1]),'linear coefficient')
    v[0]=start()
    return v


if __name__=='__main__':
    print('Orbit dimensions',len(labels()),len(nullspace()),flush=True)
    c=small()
    for n in range(6):
        print(n,max(abs(x) for x in c[n]),[sum(abs(q) for q in apply(P,c[n]))!=0 for P in split()],flush=True)
