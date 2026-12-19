"""Integer verification of three-factor inequalities for the five-cycle.

The entries of a Clebsch--Gordan matrix are computed from binomials.
The sign tests use the explicit error margins proved in the paper.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import comb, isqrt
from pathlib import Path
import sys
import json


def require(p, msg):
    if not p:
        raise ValueError(msg)


Q = 10**36
D = 10**14
UNIT = 10**5


def root(x):
    return isqrt(x.numerator*Q*Q//x.denominator)


def rroot(a, b):
    return (1 if a >= 0 else -1)*root(a*a*b)


def spins(a, b):
    return range(abs(a-b), a+b+1, 2)


@cache
def coefs(a, b, r):
    require(r in spins(a, b), 'spin')
    h = (a+b-r)//2
    w = [F((-1)**i*comb(h,i), comb(a,i)*comb(b,h-i)) for i in range(h+1)]
    N = sum((-1)**i*comb(h,i)*v for i,v in enumerate(w))
    return h, w, N


@cache
def channel(a, b, r, k=0):
    h, w, N = coefs(a, b, r)
    require(0 <= k <= r, 'magnetic index')
    out = {}
    for i in range(max(0, h+k-b), min(a,h+k)+1):
        j = h+k-i
        u = sum(comb(i,t)*comb(j,h-t)*z for t,z in enumerate(w))
        v = F(comb(a,i)*comb(b,j),comb(r,k))/N
        out[i,j] = rroot(u, v)
    return out


@cache
def vector(a,b,c,r,j):
    out = {}
    for (k,l), u in channel(r,c,j).items():
        for (x,y), v in channel(a,b,r,k).items():
            out[x,y,l] = u*v//Q
    return out


@cache
def rec(S,r,j,t,p):
    A = vector(*S,r,j)
    B = vector(*(S[i] for i in p),t,j)
    return sum(u*B.get(tuple(w[h] for h in p),0) for w,u in A.items())//Q


@cache
def transpose(r,b,s,d,j):
    # Reversal on the last representation of each product.
    out = []
    for t in spins(r,d):
        if t not in spins(s,b):
            continue
        v = 0
        for (x,y),u in channel(r,b,j).items():
            for (z,w),h in channel(s,d,j).items():
                k = x+d-w-(r+d-t)//2
                if 0 <= k <= t:
                    v += ((-1)**(y+w)*u*h*channel(r,d,t,k)[x,d-w]
                          *channel(s,b,t,k)[z,b-y])
        out.append((t,v//Q**3))
    return out


def modes(code):
    a,b,*u = map(int,code)
    out = []
    for i,q in enumerate(u):
        for s in range(4):
            k = (q-a*(1-2*(s&1))-b*(1-2*(s>>1)))%5
            out.extend([(i,s,k,3 if k else 5),(i,s,k,1)])
    return out


def pair(J,a,b):
    x,y = J[a],J[b]
    for r in spins(x,y):
        if a != b or (x+y-r)%4 == 0:
            yield r


def classes(M, sign):
    J = [s for i,u,k,s in M]
    G = [(int(i == 0),int(i == 1),u&1,u>>1) for i,u,k,s in M]
    D0 = defaultdict(list)
    for a,b in combinations_with_replacement(range(len(M)),2):
        for c in range(len(M)):
            f = tuple(x+y+sign*z for x,y,z in zip(G[a],G[b],G[c]))
            for r in pair(J,a,b):
                for j in spins(r,J[c]):
                    D0[f,j].append((a,b,c,r))
    return D0


@cache
def identical(a,j):
    # Highest-vector multiplicity in the symmetric cube.
    mult = Counter(3*a-2*(u+v+w)
                   for u,v,w in combinations_with_replacement(range(a+1),3))
    n = mult[j]-mult[j+2]
    require(n in (0,1), 'symmetric cube multiplicity')
    if n == 0:
        return []
    L = [r for r in spins(a,a) if (2*a-r)%4 == 0 and j in spins(r,a)]
    for t in L:
        C = [(r,(Q*int(t==r)+2*rec((a,a,a),t,j,r,(2,1,0)))//3) for r in L]
        if dict(C)[t] > Q//10:
            return C
    raise ValueError('symmetric cube vector')


def compressed(M,j,L):
    J = [s for i,u,k,s in M]
    blocks = defaultdict(list)
    for v in L:
        blocks[tuple(sorted(v[:3]))].append(v)
    out = []
    for f,terms in sorted(blocks.items()):
        a,b,c = f
        if a == c:
            R = identical(J[a],j)
            if R:
                out.append([((a,a,a,r),v) for r,v in R])
            continue
        if b == c:
            a,b,c = b,c,a
        u = a,b,c
        S = J[a],J[b],J[c]
        for t in pair(J,a,b):
            if j not in spins(t,J[c]):
                continue
            col = []
            for v in terms:
                x,y,z,r = v
                p = next(p for p in permutations(range(3)) if tuple(u[i] for i in p) == v[:3])
                value = rec(S,t,j,r,p)
                if value:
                    col.append((v,value*root(2-int(x==y))//Q))
            require(0 < len(col) <= 18, 'symmetry map')
            out.append(col)
    return out


def shift5(x):
    return (x<<1)%32 + (x>>4)


def mover_errors():
    for x,z in product(range(32), repeat=2):
        if (x|z).bit_count() > 2:
            continue
        u,v = x,z
        L = []
        for _ in range(5):
            L.append((u,v))
            u,v = shift5(u),shift5(v)
        if min(L) == (x,z):
            yield x,z


def cycle(t,i):
    for _ in range(i):
        t = shift5(t)
    return t


@cache
def highest(k,s):
    if s == 5:
        require(k == 0, 'symmetric mode')
        return [(0,0,1)], 1
    if s == 3:
        require(k != 0, 'nonsymmetric mode')
        return [(1<<i, -i*k%5, 1) for i in range(5)], 5
    require(s == 1, 'small mode')
    W = []
    for a in (1,2):
        seed = (1<<a)|(1<<(5-a))
        for t in range(5):
            for v in ((3-a,a-3) if k else (0,)):
                W.append((cycle(seed,t),(v-t)*k%5,3-2*a))
    return W,(15 if k else 10)


@cache
def ket(k,s,i):
    H,n = highest(k,s)
    out = defaultdict(list)
    for x,p,v in H:
        for y in range(32):
            if not x&y and y.bit_count() == i:
                out[x|y].append((p,v))
    return out


def two_real(a,b):
    # Approximate Q(a+b alpha) using floor(Q alpha).
    require(abs(b) < 10**6, 'field coefficient bound')
    return (a*Q + b*((isqrt(5*Q**2)-Q)//2))//1


@cache
def multiplets(k,s,l,t,r):
    h,w,N = coefs(s,t,r)
    norm = root(1/(N*highest(k,s)[1]*highest(l,t)[1]))
    require(norm < 10**6*Q, 'root bound')
    out = []
    for x,z in mover_errors():
        coeff = [F(0) for _ in range(5)]
        for i,b in enumerate(w):
            X = ket(k,s,i)
            Y = ket(l,t,t-h+i)
            u = b*(-1)**(t-h+i)
            for y,R in Y.items():
                for (p,e),(q,f) in product(X.get(x^y,()),R):
                    coeff[(q-p)%5] += u*e*f*(-1)**((y&z).bit_count())
        a,b,c,d,e = coeff
        v = (2*a-c-d,b+e-c-d),(b-e,c-d)
        for j,(g,w0) in enumerate(v):
            val = norm*two_real(g,w0)//Q
            require(abs(val) < 10*Q, 'error projection')
            if val:
                out.append((x,z,j,val))
    return out


@cache
def tests(A,B,r):
    i,u,k,s = A
    j,v,l,t = B
    out = []
    for x,z,f,val in multiplets(k,s,l,t,r):
        for b in range(4):
            if ((u^v)|b).bit_count() + (x|z).bit_count() > 2:
                continue
            h = (-1)**((v&b).bit_count())*val
            label = (u^v,b,x,z,f,r)
            if i != j:
                out.append((label+(i,j), h))
            elif i:
                out.append((label+(i,i), h))
            else:
                out.extend([(label+(1,1),-h),(label+(2,2),-h)])
    return out


@cache
def coeff(a,m,b,r,j,t,equal,flip):
    q = rec((a,m,b),r,j,t,(0,2,1))
    if flip:
        q *= (-1)**((a+m-r)//2)
    return q if equal else q*root(F(1,2))//Q


def constraints(M,j,L):
    # Index by a marked mode and a two-column equation.
    H = defaultdict(list)
    for i,(u,v,w,r) in enumerate(L):
        for p,q in ([(u,v)] if u == v else [(u,v),(v,u)]):
            a,m,b = M[p][-1], M[q][-1], M[w][-1]
            for t in spins(a,b):
                if j not in spins(m,t):
                    continue
                c = coeff(a,m,b,r,j,t,u==v,p!=u)
                if not c:
                    continue
                for key,x in tests(M[p],M[w],t):
                    val = (c*x*D)//Q**2
                    if val:
                        H[q,key].append((i,val))
    return H


def positive(A,lab):
    n = len(A)
    for i in range(n):
        p = A[i][i]
        require(p > 0, ('pivot',lab,i,p))
        for j in range(i+1,n):
            u = A[j]
            h = u[i]
            if h:
                for k in range(i+1,j+1):
                    u[k] -= h*A[k][i]//p
            u[j] -= n


def dominate(H,T,div,lab):
    n = len(T)
    K = [[0]*(i+1) for i in range(n)]
    for v in H.values():
        for k,(i,x) in enumerate(v):
            u = K[i]
            for j,y in v[:k+1]:
                u[j] += x*y
    for i,v in enumerate(K):
        for j,x in enumerate(v):
            v[j] = x//div - UNIT*T[i][j]
        v[i] -= n+1
    positive(K,lab)


def triangle(line,n):
    L = json.loads(line)
    require(len(L) == n*(n+1)//2 and all(type(v) is int and abs(v) <= 10**10 for v in L),
            'integer matrix')
    return [L[i*(i+1)//2:(i+1)*(i+2)//2] for i in range(n)]


def mixed(M,stream,scale):
    D0 = classes(M,-1)
    N = 0
    rows = {}
    require(0 < scale <= 10**12 and D**2 % (UNIT*scale) == 0, 'Gram scale')
    div = D**2//(UNIT*scale)
    for (f,j),L in sorted(D0.items()):
        T = triangle(next(stream),len(L))
        H = constraints(M,j,L)
        require(4*len(H)*len(L) < div, 'Gram rounding')
        dominate(H,T,div,('mixed',f,j))
        idx = {t:i for i,t in enumerate(L)}
        for i,v in enumerate(L):
            A = T[i]+[t[i] for t in T[i+1:]]
            rows[v,j] = A,idx
        N += len(L)
    require(next(stream,None) is None, 'extra rows')
    return rows,len(D0),N


def reorganize(M,j,L,rows):
    J = [s for i,u,k,s in M]
    Z = []
    for i,(a,m,b,r) in enumerate(L):
        R = []
        for p,q,d,s in L[:i+1]:
            h = 0
            for t,v in transpose(r,J[b],s,J[d],j):
                A,idx = rows[(a,m,d,r),t]
                h += v*A[idx[p,q,b,s]]
            R.append(h)
        Z.append(R)
    for i,v in enumerate(Z):
        v.extend(q[i] for q in Z[i+1:])
    return Z


def holomorphic(M,rows):
    pieces = classes(M,1)
    n = count = 0
    for (f,j),L in sorted(pieces.items()):
        W = compressed(M,j,L)
        if not W:
            continue
        Z = reorganize(M,j,L,rows)
        idx = {t:i for i,t in enumerate(L)}
        B = [[(idx[t],h) for t,h in col] for col in W]
        h = len(B)
        K = []
        for i,G in enumerate(B):
            v = [sum(x*Z[t][r] for t,x in G) for r in range(len(L))]
            u = [(UNIT*sum(y*v[s] for s,y in col))//Q**3 for col in B[:i+1]]
            u[i] -= 2*h
            K.append(u)
        positive(K,('product',f,j))
        count += 1
        n += h
    return count,n


def verify(file,code,scale):
    M = modes(code)
    with file.open(encoding='ascii') as stream:
        require(next(stream).strip() == code, 'case')
        rows,a,b = mixed(M,stream,scale)
    print('Three-factor mixed',code,a,b,flush=True)
    m,n = holomorphic(M,rows)
    print('Three-factor product',code,m,n,flush=True)
    return a,b,m,n


CASES = {
    '11023': (1276, 47400, 1036, 16104),
    '12012': (1162, 44364, 924, 15084),
    '12014': (1138, 44364, 932, 15084),
    '12123': (1204, 45810, 983, 15570),
}


def main(only=()):
    root = Path(__file__).resolve().parent
    require(set(CASES) == {'11023', '12012', '12014', '12123'},
            'case coverage')
    for c in only or sorted(CASES):
        require(c in CASES, 'unknown spectrum')
        totals = verify(root/('spin'+c+'.txt'), c, 10**9)
        require(totals == CASES[c], 'block or pivot count')


if __name__ == '__main__':
    main(sys.argv[1:])
