"""Four copies on seven sites. Exact arithmetic only.

An entry in a symmetric tensor is indexed by the sorted word, with no
multinomial factor. A change of basis acts separately on each letter.
"""
from collections import Counter,defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations,combinations_with_replacement,permutations,product
from math import gcd,lcm,comb,prod,factorial
from pathlib import Path
import json

def check(test,*why):
    if not test:raise ValueError(why)

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def tr(A):
    return [list(t) for t in zip(*A)]

def mat(A,B):
    T=tr(B)
    return [[sum(x*y for x,y in zip(r,c)) for c in T] for r in A]

def add(*pairs):
    return [[sum(a*A[i][j] for a,A in pairs) for j in range(len(row))]
            for i,row in enumerate(pairs[0][1])]

def inverse(A):
    n=len(A)
    B=[[Fraction(x) for x in u+v] for u,v in zip(A,eye(n))]
    for k in range(n):
        i=next(i for i in range(k,n) if B[i][k])
        B[k],B[i]=B[i],B[k]
        B[k]=[x/B[k][k] for x in B[k]]
        for i in range(n):
            if i!=k and B[i][k]:
                B[i]=[x-B[i][k]*y for x,y in zip(B[i],B[k])]
    return [row[n:] for row in B]

def parity(g):
    return (-1)**sum(a>b for a,b in combinations(g,2))

def swap(i,j):
    t=list(range(4))
    t[i],t[j]=t[j],t[i]
    return tuple(t)

def perm(g,d=2):
    # P_g sends an input word v to (v[g[0]],...,v[g[3]]).
    rows=eye(d**4)
    out=[None]*len(rows)
    for row,w in zip(rows,product(range(d),repeat=4)):
        key=sum(d**(3-i)*w[x] for i,x in enumerate(g))
        out[key]=row
    return out

ID=(0,1,2,3)
GROUP=list(permutations(ID))
LETTERS=[()]+list(combinations(ID,2))+list(combinations(ID,3))+[
    ID,(0,2,1,3),(0,3,1,2)]
WORDS=[bytes(w) for w in combinations_with_replacement(range(14),7)]

def local_basis():
    # B_ij = I - 2 swap_ij. The ordered triple is skew.
    B={():eye(16)}
    for w in LETTERS[1:]:
        i,j=w[:2]
        if len(w)==2:
            B[w]=add((1,B[()]),(-2,perm(swap(i,j))))
        if len(w)==3:
            k=w[2]
            B[w]=add((1,mat(B[i,j],B[i,k])),(1,B[j,k]))
        if len(w)==4:B[w]=mat(B[i,j],B[w[2:]])
    for w,M in B.items():
        check(tr(M)==add(((-1)**len(w),M)),'transpose parity')
    return list(B.values())

def relabel(w,g):
    t=tuple(g[i] for i in w)
    if len(t)==4:
        a,b=sorted((sorted(t[:2]),sorted(t[2:])))
        return tuple(a+b),1
    return tuple(sorted(t)),parity(t) if len(t)==3 else 1

def actions(B):
    for g in GROUP:
        maps=[relabel(t,g) for t in LETTERS]
        p=bytes(LETTERS.index(u) for u,s in maps)
        n=bytes(s<0 for u,s in maps)
        U=perm(g)
        for M,j,minus in zip(B,p,n):
            check(mat(tr(U),mat(M,U))==add(((-1)**minus,B[j])),'relabel',g)
        yield bytes.maketrans(bytes(range(14)),p),bytes.maketrans(bytes(range(14)),n)

def expand(nums,B):
    acts=list(actions(B))
    out={}
    free=0
    for w in WORDS:
        if w in out:continue
        if sum(7<=i<11 for i in w)%2:
            out[w]=0
            continue
        orbit={}
        forced=False
        for p,t in acts:
            v=bytes(sorted(w.translate(p)))
            s=(-1)**sum(w.translate(t))
            if v in orbit and orbit[v]!=s:forced=True
            orbit[v]=s
        u=0 if forced else nums[free]
        free+=int(not forced)
        for v,s in orbit.items():out[v]=s*u
    check(free==len(nums)==2339 and len(out)==77520,'coverage')
    return out

def coeff(B,P):
    # Columns express B_j P in the independent basis B.
    A=[sum(Y,[]) for Y in B]
    D=[sum(mat(Y,P),[]) for Y in B]
    T=mat(inverse(mat(A,tr(A))),mat(A,tr(D)))
    check(mat(tr(T),A)==D,'right permutation')
    return T

def integer(T):
    d=lcm(*(x.denominator for row in T for x in row))
    return [[int(x*d) for x in row] for row in T],d

def eliminate(T):
    """Record inverse integer row operations. In reverse order these
    construct the rows from a scaled permutation. Every intermediate
    matrix has integral entries."""
    A=[row[:] for row in T]
    ops=[]
    used=set()
    for j in range(len(T)):
        i=min((i for i,row in enumerate(A) if i not in used and row[j]),
              key=lambda i:(abs(A[i][j]),sum(bool(x) for x in A[i])))
        used.add(i)
        for k,row in enumerate(A):
            if k==i or not row[j]:continue
            a,b=A[i][j],row[j]
            z=[a*x-b*y for x,y in zip(row,A[i])]
            h=gcd(*z)
            A[k]=[x//h for x in z]
            # Inverse operation: row k <- (h row k + b row i) / a.
            d=gcd(a,b,h)
            ops.append((k,i,h//d,b//d,a//d))
    p=bytes(next(i for i,a in enumerate(row) if a) for row in A)
    c=[sum(row) for row in A]
    check(len(set(p))==14,'permutation')
    return p,c,ops[::-1]

@cache
def multiples(i):
    return tuple(tuple(w for w in WORDS if w.count(i)==r) for r in range(1,8))

def power(T,Y):
    """Compute T tensor power 7 on a symmetric tensor."""
    p,c,ops=eliminate(T)
    X={w:prod(c[i] for i in w)*Y[bytes(sorted(p[i] for i in w))] for w in WORDS}
    for i,j,a,b,d in ops:
        old,new=bytes([i]),bytes([j])
        # Descending multiplicity so referenced entries have not yet changed.
        for r,words in reversed(list(enumerate(multiples(i),1))):
            D=d**r
            C=[comb(r,s)*a**(r-s)*b**s for s in range(r+1)]
            for w in words:
                z=C[0]*X[w]
                for s in range(1,r+1):
                    u=bytes(sorted(w.replace(old,new,s)))
                    z+=C[s]*X[u]
                t,e=divmod(z,D)
                check(e==0,'inexact shear',i,j,w)
                X[w]=t
    return X

def kl(B,X):
    T,d=integer(coeff(B,perm(swap(0,1))))
    Z=power(T,X)
    low=[w for w in WORDS if sum(0 in LETTERS[i] for i in w)<3]
    for w in low:
        check(3*Z[w]==d**7*X[w],'KL',w)
    return len(low)

def alt(B,X):
    # Trace only. PSD of M then implies the full alternating kernel.
    mult={w:5040//prod(factorial(i) for i in Counter(w).values()) for w in WORDS}
    total=0
    for g in GROUP:
        P=perm(g)
        trace=[sum(a*b for u,v in zip(M,tr(P)) for a,b in zip(u,v)) for M in B]
        total+=parity(g)*sum(X[w]*mult[w]*prod(trace[j] for j in w) for w in WORDS)
    check(total==0,'alternating trace')

def weight_vectors():
    # Orthogonal highest weights of dimensions 1,3,2.
    def v(*pairs):
        row=[0]*16
        for i,x in pairs:row[i]=x
        return row
    F=[[v((0,1))],
       [v((1,1),(2,-1)),v((4,1),(8,-1)),v((1,1),(2,1),(4,-1),(8,-1))],
       [v((5,1),(10,1),(6,-1),(9,-1)),
        v((5,1),(10,1),(6,1),(9,1),(3,-2),(12,-2))]]
    return F

def entries(M):
    return [z for f in weight_vectors() for v in mat(f,mat(M,tr(f))) for z in v]

def change(B,p,g):
    T=coeff(B,perm(g))
    # Spin transpose acts by a sign per supported factor.
    J=[[(-1)**sum(i<p for i in w)*x for x in row] for row,w in zip(T,LETTERS)]
    D=mat(tr([entries(M) for M in B]),J)
    U,d=integer(D)
    check(d==1,'integral local matrix')
    return U

CASES=[(0,ID),(1,ID),(1,swap(0,1)),(2,ID),(2,swap(0,2)),(2,(2,3,0,1))]


# Polynomial matrix entries in a 3 x 3 or 2 x 2 indeterminate matrix.
def mul(A,B):
    C=defaultdict(int)
    for i,a in A.items():
        for j,b in B.items():C[bytes(sorted(i+j))]+=a*b
    return {k:v for k,v in C.items() if v}

@cache
def minor(d,i,j):
    offset={3:1,2:10}[d]
    return {bytes(sorted(offset+d*a+b for a,b in zip(i,k))):parity(k)
            for k in permutations(j)}

@cache
def sym_power(d,h,x,y):
    # For sorted index lists x,y keep the left list fixed and sum over
    # distinct arrangements of the right. block() supplies the number
    # of distinct left arrangements by simultaneous site symmetry.
    if not x:return {b'':1}
    idx=list(combinations(range(d),h))
    row=defaultdict(int)
    for j,t in enumerate(y):
        if j and y[j-1]==t:continue
        part=mul(minor(d,idx[x[0]],idx[t]),sym_power(d,h,x[1:],y[:j]+y[j+1:]))
        for k,v in part.items():row[k]+=v
    return dict(row)

@cache
def mult(x):
    return factorial(len(x))//prod(factorial(i) for i in Counter(x).values())

def monoms(d,h,n):
    return list(combinations_with_replacement(range(comb(d,h)),n))

def partitions():
    for a in range(8):
        for b in range((7-a)//2+1):
            for c in range((7-a-2*b)//3+1):
                n=7-a-2*b-3*c
                for d in range(n+1):
                    for e in range((n-d)//2+1):
                        yield (a,b,c,d,e,n-d-2*e)

def block(spec):
    # Alternating factors are sums with signs. Row permutations of the
    # minors give h!. We keep these constants so the diagonal is the
    # actual squared norm in the original orthogonal product basis.
    a,b,c,d,e,f=spec
    groups=[(3,1,a),(3,2,b),(3,3,c),(2,1,d),(2,2,e)]
    order=list(product(*(monoms(*s) for s in groups)))
    const=2**(b+e)*6**c
    out=[]
    for i,x in enumerate(order):
        scale=const*prod(mult(w) for w in x)
        row=[]
        for y in order[:i+1]:
            poly={bytes(f):scale}
            for (m,h,n),u,v in zip(groups,x,y):
                if n:poly=mul(poly,sym_power(m,h,u,v))
            row.append(poly)
        out.append(row)
    return out

def evaluate(H,y):
    M=[[0]*len(H) for _ in range(len(H))]
    for i,row in enumerate(H):
        for j,poly in enumerate(row):
            M[i][j]=M[j][i]=sum(y[w]*c for w,c in poly.items())
    return M

def represented(H,g):
    # P_g need not be symmetric. Evaluate the transposed half as well.
    x=entries(perm(g))
    iv=entries(perm(tuple(g.index(i) for i in ID)))
    M=[[0]*len(H) for _ in range(len(H))]
    for i,row in enumerate(H):
        for j,poly in enumerate(row):
            M[i][j]=sum(prod(x[k] for k in w)*c for w,c in poly.items())
            if i!=j:M[j][i]=sum(prod(iv[k] for k in w)*c for w,c in poly.items())
    return M

def sparse(A):
    return [[(i,x) for i,x in enumerate(row) if x] for row in A]

def action(A,Z):
    # A Z for a sparse matrix A.
    T=tr(Z)
    return [[sum(x*y[i] for i,x in row) for y in T] for row in A]

def sand(A,Z):
    T=action(A,Z)
    return tr(action(A,tr(T)))

def congr(H):
    F=represented(H,ID)
    n=len(F)
    check(all(row[j]==0 for i,row in enumerate(F) for j in range(n) if j!=i),
          'Gram diagonal')
    c=[F[i][i] for i in range(n)]
    check(min(c)>0,'Gram')
    def matrix(g):
        # A_g M A_g^t represents P_g M P_g^*. Entries in M are
        # sesquilinear form values in our orthogonal basis.
        P=represented(H,g)
        A=[[Fraction(v,d) for v,d in zip(row,c)] for row in P]
        return A
    return matrix

def comp1(R,U,C):
    # H=S_3 intertwiners. H contains the cycle of 1,2,3 and the swap 2,3.
    W=[C(g) for g in (ID,(0,2,3,1),(0,3,1,2))]
    B=C(swap(2,3))
    L,d=integer(W[0]+W[1]+W[2]+B)
    n=len(R)
    mats=L[:n],L[n:2*n],L[2*n:3*n]
    B=L[3*n:]
    V=action(sparse(B),U)
    # G_+^{-1}=I/2-J/10, G_-^{-1}=I/4+J/4.
    p=add((d,U),(1,V))
    m=add((d,U),(-1,V))
    diag=add((10,p),(5,m))
    all_=add((-2,p),(5,m))
    return add((40*d**3,R),(-1,sand(sparse(add(*[(1,W) for W in mats])),all_)),
               *((-1,sand(sparse(W),diag)) for W in mats))

def comp2(R,U,V,C):
    # H=S_2 x S_2, order I, left, right, both.
    gs=[ID,swap(0,1),swap(2,3),(1,0,3,2)]
    L,d=integer(sum([C(g) for g in gs],[]))
    n=len(R)
    M=[L[k:k+n] for k in range(0,4*n,n)]
    # Trivial Gram 3(3I+X) on I and left. Adjoint Gram 3I+X1+X2.
    out=[(360*d*d,R)]
    for e in (-1,1):
        W=add((1,M[0]),(e,M[1]))
        out.append((-(360//(6*(3+e))),sand(sparse(W),V)))
    A=add((3,U),(-1,V))
    for e,f in product((-1,1),repeat=2):
        W=add((1,M[0]),(e,M[1]),(f,M[2]),(e*f,M[3]))
        out.append((-(360//(12*(3+e+f))),sand(sparse(W),A)))
    return add(*out)

def reduce_mod(A,p):
    # Pivots of modular Gaussian elimination suggest independent indices.
    R=[[x%p for x in row] for row in A]
    I=[]
    for j in range(len(A)):
        k=len(I)
        i=next((i for i in range(k,len(A)) if R[i][j]),None)
        if i is None:continue
        I.append(j)
        R[k],R[i]=R[i],R[k]
        b=pow(R[k][j],-1,p)
        row=[(v*b)%p for v in R[k][j:]]
        R[k][j:]=row
        for t,r in enumerate(R):
            h=r[j]
            if k!=t and h:
                r[j:]=[(v-h*w)%p for v,w in zip(r[j:],row)]
    return I,R

def reconstruct(x,p):
    if not x:return 0
    a,b,u,v=p,x,0,1
    while 2*b*b>p:
        q,r=divmod(a,b)
        a,b,u,v=b,r,v,u-q*v
    return Fraction(b,v)

def independent(A,p=(1<<61)-1):
    I,R=reduce_mod(A,p)
    for j in range(len(A)):
        if j in I:continue
        # Propose rational coefficients and check the full equality
        # A[:,j] = A[:,I] * coeff exactly for the original integers.
        a=[reconstruct(R[i][j],p) for i in range(len(I))]
        d=lcm(*(v.denominator for v in a))
        combi=[(i,int(x*d)) for i,x in zip(I,a) if x]
        if any(row[j]*d!=sum(row[t]*b for t,b in combi) for row in A):
            raise ValueError(('kernel proposal failed',j,len(I)))
    return I

def inner(A,bits=160):
    # Round down and subtract nI. For an n-square symmetric matrix with
    # entrywise errors <1 this is a Loewner lower bound by row sums.
    n=len(A)
    if not n:return
    t=max(abs(A[i][i]) for i in range(n))
    if not t:raise ValueError('nonpositive diagonal')
    B=[[(x<<bits)//t for x in row] for row in A]
    for i in range(n):B[i][i]-=n
    for k,row in enumerate(B):
        h=row[k]
        if h<=0:raise ValueError(('nonpositive lower pivot',k,n,h))
        # The Schur complement rounded down, minus (n-k-1)I.
        for i in range(k+1,n):
            r=B[i]
            v=row[i]
            for j in range(i,n):r[j]+=(-v*row[j])//h
            r[i]-=n-k-1

def rank_psd(A):
    if A!=[list(r) for r in zip(*A)]:raise ValueError('asymmetric')
    I=independent(A)
    inner([[A[i][j] for j in I] for i in I])
    return len(I)


def verify_blocks(Y):
    ranks=[0]*6
    count=0
    for spec in partitions():
        H=block(spec)
        C=congr(H)
        M,R,U,S,V,W=[evaluate(H,y) for y in Y]
        A=add((3,V),(-1,W))
        B=comp1(R,U,C)
        D=comp2(S,V,W,C)
        for i,Z in enumerate((M,U,W,A,B,D)):
            try:ranks[i]+=rank_psd(Z)
            except ValueError as err:raise ValueError((spec,i,str(err))) from err
        count+=1
        if count%30==0:print('Checked',count*6,'blocks',flush=True)
    check(count==153,'block count')
    print('PSD matrices',count*6,'rank sums',ranks,flush=True)
    return ranks


def local_checks(B):
    # Independent decomposition of all sixteen basis vectors into
    # highest-weight subspaces and their lowered copies.
    def lower(v):
        return [sum(v[i^a] for a in (1,2,4,8) if i&a) for i in range(16)]
    family=[]
    for r,f in enumerate(weight_vectors()):
        J=f
        ratio=1
        for j in range(5-2*r):
            if j:ratio*=j*(5-2*r-j)
            family.append((J,f,ratio))
            J=[lower(u) for u in J]
        check(not any(any(u) for u in J),'lowering')
    Q=sum([J for J,f,c in family],[])
    check(len(Q)==16,'local dimension')
    G=mat(Q,tr(Q))
    check(all(r[i]>0 and sum(map(abs,r))==r[i] for i,r in enumerate(G)),'orthogonality')
    for M in B:
        A=mat(Q,mat(M,tr(Q)))
        D=[[0]*16 for _ in range(16)]
        k=0
        for J,f,c in family:
            for i,row in enumerate(mat(f,mat(M,tr(f)))):
                D[k+i][k:k+len(f)]=[x*c for x in row]
            k+=len(f)
        check(A==D,'local copies')
    for t,M in zip(LETTERS,B):
        # Check that a coordinate is the identity outside t, and
        # traceless on each specified slot. This also checks spin signs.
        for j in ID:
            a=1<<(3-j)
            for u,v in product(range(16),repeat=2):
                s=0 if (u^v)&a else M[u&~a][v&~a]+M[u|a][v|a]
                check(s==(0 if j in t else 2*M[u][v]),'local support')

def weight_checks(X,values=None):
    """Evaluate the entire 8 by 8 matrix of enumerator second moments."""
    # For a local letter B, the polynomial is tr(B (I-u B01)(I-v B23))/16.
    # In this basis each nonzero polynomial is one monomial.
    if values is None:
        values=[3000,45,600,540,14346,54367,46278,8824]
    target=[[a*b for b in values] for a in values]
    W=[[0]*8 for _ in range(8)]
    B=local_basis()
    terms=[B[0],add((-1,B[1])),add((-1,B[6])),mat(B[1],B[6])]
    monomial={}
    for i,M in enumerate(B):
        for j,T in enumerate(terms):
            val=sum(a*b for r,s in zip(M,tr(T)) for a,b in zip(r,s))
            if val:
                check(i not in monomial and val%16==0,'local weight transform')
                monomial[i]=(j%2,j//2,val//16)
    for w,t in X.items():
        if t and all(i in monomial for i in w):
            p,q,c=zip(*(monomial[i] for i in w))
            W[sum(p)][sum(q)]+=prod(c)*mult(w)*t
    den=X[bytes(7)]
    check(add((values[0]**2,W))==add((den,target)),'joint weights')
    print('All 64 weight products verified.',flush=True)



def raw_symmetry(y):
    # Verify the transpose before reconstructing triangular blocks.
    # Indices are scalar 0, three-by-three 1..9 and two-by-two 10..13.
    transpose=bytes.maketrans(bytes(range(14)),
                               bytes([0,1,4,7,2,5,8,3,6,9,10,12,11,13]))
    for w,x in y.items():
        check(x==y[bytes(sorted(w.translate(transpose)))],'raw transpose',w)


def run(path,pure=False):
    nums=json.loads(Path(path).read_text())
    check(type(nums)==list and all(type(t)==int for t in nums) and nums[0]>0,
          'integer normalization')
    B=local_basis()
    local_checks(B)
    X=expand(nums,B)
    if pure:
        values=[3,0,0,1,15,54,46,9]
        for w,x in X.items():
            if x:
                for j in range(4):
                    check(sum(j in LETTERS[t] for t in w) not in (1,2),'pure slot')
        for k in (0,1):
            check(sum((-1)**j*v*(1 if k==0 else 21-4*j)
                      for j,v in enumerate(values))==0,'shadow',k)
        weight_checks(X,values)
    else:
        weight_checks(X)
    alt(B,X)
    equations=kl(B,X)
    print('Raw words',len(X),'parameters',len(nums),'KL identities',equations,
          'alternating trace zero',flush=True)
    Y=[]
    for p,g in CASES:
        Y.append(power(change(B,p,g),X))
        raw_symmetry(Y[-1])
        print('Exact transform',p,g,'nonzero',sum(bool(x) for x in Y[-1].values()),
              flush=True)
    ranks=verify_blocks(Y)
    if pure:
        check(ranks==[2224,1953,969,1874,1633,1377],'unexpected pure ranks')
    else:
        check(ranks==[2586,2288,1197,2128,1739,1469],'unexpected ranks')


if __name__=='__main__':
    import sys
    if len(sys.argv)==1:
        run(Path(__file__).with_name('moments8.json'))
        run(Path(__file__).with_name('pure8.json'),pure=True)
    elif sys.argv[1:]==['--pure']:
        run(Path(__file__).with_name('pure8.json'),pure=True)
    elif sys.argv[1:]==['--unrestricted']:
        run(Path(__file__).with_name('moments8.json'))
    else:
        raise SystemExit('expected --pure, --unrestricted or no options')
