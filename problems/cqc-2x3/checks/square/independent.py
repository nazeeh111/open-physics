"""Independently reconstruct both Gram matrices from their mathematical specification.
Integer arithmetic throughout. Requires Python 3.9+.
"""
from collections import Counter, defaultdict
from itertools import permutations, combinations, product
from math import gcd, prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O so all algebraic checks are active.")

n=range(3)
grid=list(product(n, repeat=2))
labels=range(6)
sets=[s for d in (2,3) for s in combinations(labels,d)]
nodes=list(product(sets,grid))
where={x:k for k,x in enumerate(nodes)}
N=len(nodes)
assert N==315
NN=range(N)

# Integers in Z[omega], omega^2=-1-omega.
class W:
    def __init__(self,r,s=0):
        self.r,self.s=r,s
    def __repr__(self):
        return f'({self.r}+{self.s}w)'
    def __add__(self,other):
        if isinstance(other,int):other=W(other)
        return W(self.r+other.r,self.s+other.s)
    __radd__=__add__
    def __mul__(self,other):
        if isinstance(other,int):other=W(other)
        return W(self.r*other.r-self.s*other.s,self.r*other.s+self.s*other.r-self.s*other.s)
    __rmul__=__mul__
    def __eq__(self,other):
        if isinstance(other,int):other=W(other)
        return self.r==other.r and self.s==other.s
    def cc(self):
        return W(self.r-self.s,-self.s)
    def integral(self,den=1):
        assert self.s==0 and self.r%den==0
        return self.r//den

def phase(x):
    return (W(1),W(0,1),W(-1,-1))[x%3]

def mat(f):
    return [[f(j,k) for k in n] for j in n]

def mul(A,B):
    return mat(lambda i,j:sum(A[i][k]*B[k][j] for k in n))

def trace(A):
    return sum(A[i][i] for i in n)

def adj(A):
    return mat(lambda i,j:A[j][i].cc())

def add(*terms):
    return mat(lambda i,j:sum(c*A[i][j] for c,A in terms))

def identity(d):
    return mat(lambda i,j:W(d*int(i==j)))

def scalar_entries(A):
    return [x for row in A for x in row]

F=mat(lambda j,k:phase(j*k)) # sqrt(3)*F
Q=[mat(lambda j,k:W(3*int(j==k==i))) for i in n] # 3Q
R=[mat(lambda j,k:F[j][i]*F[k][i].cc()) for i in n] # 3R
B=[mat(lambda j,k:phase(q*(j-k))*int((j+k-2*p)%3==0)) for p,q in grid]
assert mul(F,adj(F))==identity(3)
assert all(trace(mul(U,V))==3 for U,V in product(Q,R))
for (p,q),U in zip(grid,B):
    assert adj(U)==U
    assert mul(mul(adj(F),U),F)==add((3,B[grid.index((q,(-p)%3))]))
    for (r,s),V in zip(grid,B):
        assert trace(mul(U,V))==3*int(p==r and q==s)
J=[]
for t,A in enumerate(Q+R):
    sixJ=[]
    for (p,q),U in zip(grid,B):
        row=[]
        for (r,s),V in zip(grid,B):
            c=trace(mul(U,add((1,mul(A,V)),(1,mul(V,A))))).integral(3)
            if t<3:
                assert c==(p==r)*(2 if p==t else (3*int(q==s)-1))
            else:
                assert c==(q==s)*(2 if q==t-3 else (3*int(p==r)-1))
            row.append(c)
        sixJ.append(row)
    J.append(sixJ)
print('Checked 6*9*9 grid coefficients, Fourier conjugation and orthonormality over Z[omega].')

# Canonicalize each unordered pair under the individual group actions.
S3=list(permutations(n))
def act(p,q):
    g=p+tuple(3+x for x in q)
    return tuple(where[(tuple(sorted(g[x] for x in S)), (p[i],q[j]))] for S,(i,j) in nodes)
action={(p,q):act(p,q) for p,q in product(S3,repeat=2)}
swap=tuple(where[(tuple(sorted((x+3)%6 for x in S)),(j,i))] for S,(i,j) in nodes)
def unpack(a,b):
    data=json.loads(Path(f'gram_{a}_{b}.json').read_text())
    x,y,den,values=data
    assert (a,b)==(x,y) and type(den)==int and den>0
    assert all(type(z)==int for z in values)
    assert len(values)==(829 if a==b else 1623)
    actions=list(action.values())
    if a==b: actions += [tuple(swap[k] for k in h) for h in list(actions)]
    assert len(set(actions))==(72 if a==b else 36)
    orbits={}
    M=[[None]*N for _ in NN]
    for i,j in combinations(range(N+1),2):
        j-=1
        pair=min((u,v) if u<=v else (v,u) for u,v in ((g[i],g[j]) for g in actions))
        if pair not in orbits:
            assert pair==(i,j)
            orbits[pair]=values[len(orbits)]
        M[i][j]=M[j][i]=orbits[pair]
    assert len(orbits)==len(values)
    print(f'{a=}, {b=}, integer data {len(orbits)} entries, denominator {den}')
    return M,den

def check_polynomial(a,b,M,den):
    # Assemble all 18^2 scalar Laurent polynomials including both mixed orientations.
    co=defaultdict(lambda:defaultdict(int))
    for i,(U,t) in enumerate(nodes):
        d=(len(U)-2)*9+i%9
        for j,(V,s) in enumerate(nodes):
            key=(len(U),len(V),tuple((l in V)-(l in U) for l in labels))
            co[key][d%9,j%9]+=6*M[i][j]
    counts=Counter((u,v) for u,v,e in co)
    assert counts[2,2]+counts[2,3]+counts[3,3]==388
    assert counts[2,3]==counts[3,2]
    sixL2=6*(a*a+b*b)+4*a*b
    for t,A in enumerate(J):
        for u,v,sgn in [(2,3,1),(3,2,-1)]:
            key=(u,v,tuple(sgn*int(k==t) for k in labels))
            assert key in co
            for i,j in product(range(9),repeat=2):
                co[key][i,j]+=den*(a if t<3 else b)*A[i][j]
    lam={}
    for (u,v,e),matrix in co.items():
        assert len(matrix)==81
        if u==v:
            target=(sixL2 if u==2 else 6)*den if not any(e) else 0
        else:
            target=matrix[0,0]
            if u<v: lam[e]=target
        for (i,j),entry in matrix.items():
            assert entry==target*int(i==j)
    for e,c in lam.items():
        assert co[(3,2,tuple(-x for x in e))][0,0]==c
    print('Coefficient matrices',dict(counts),'nonzero lambda terms',sum(c!=0 for c in lam.values()))
    return lam

# Build a direct change of basis with columns in the ranges of the averaging
# operators. Use sparse integer row reduction for the span, with an independent
# full-rank check. Cross-block zeros will be tested directly, too.
def parity(p):
    return (-1)**sum(p[i]>p[j] for i,j in combinations(n,2))
def weight(p,k):
    if k==0:return 1
    if k==1:return parity(p)
    # Project to eigenspace of (01), then remove trivial or sign component.
    return 3*(int(p==(0,1,2)) + (1 if k==2 else -1)*int(p==(1,0,2)))-(1 if k==2 else parity(p))
def insert(v,basis):
    v={i:c for i,c in v.items() if c}
    while v:
        i=min(v)
        if i not in basis:
            g=gcd(*v.values())
            basis[i]={j:c//g for j,c in v.items()}
            return True
        w=basis[i]
        v={j:c for j in v.keys()|w.keys() if (c:=v.get(j,0)*w[i]-w.get(j,0)*v[i])}
    return False

def direct_basis():
    groups=[]
    combined={}
    for k,l in product(range(4),repeat=2):
        basis={}
        for j in NN:
            v=defaultdict(int)
            for (p,q),g in action.items():
                v[g[j]]+=weight(p,k)*weight(q,l)
            insert(v,basis)
        for v in basis.values():assert insert(v,combined)
        groups.append(list(basis.values()))
    assert len(combined)==N
    dims=list(map(len,groups))
    print('Independent change of basis dimensions',dims)
    assert dims==[18,7,25,25,7,3,10,10,25,10,35,35,25,10,35,35]
    return groups

def inertia(A):
    # Eliminate by congruence. Divide the whole remaining block by its positive
    # content at each stage. No divisibility premise on a previous pivot.
    positive=0
    while A:
        assert all(A[i][i]>=0 for i in range(len(A)))
        k=max(range(len(A)),key=lambda i:A[i][i])
        pivot=A[k][k]
        if pivot==0:
            assert not any(any(v) for v in A)
            break
        positive+=1
        t=[i for i in range(len(A)) if i!=k]
        A=[[pivot*A[i][j]-A[i][k]*A[k][j] for j in t] for i in t]
        content=gcd(*(x for row in A for x in row))
        if content>1:A=[[x//content for x in row] for row in A]
    return positive

def compressed(M,groups):
    ranks=[]
    for i,group in enumerate(groups):
        cols=[[sum(row[k]*c for k,c in u.items()) for row in M] for u in group]
        for j,group2 in enumerate(groups):
            if j>i:break
            A=[[sum(v[k]*c for k,c in u.items()) for u in group2] for v in cols]
            if i==j:
                assert A==[list(a) for a in zip(*A)]
                ranks.append(inertia(A))
            else:
                assert not any(any(row) for row in A)
    assert ranks==[16,7,23,23,7,3,10,10,23,10,33,33,23,10,33,33]
    print('Exact congruence: positive ranks by block',ranks,'total',sum(ranks),'null',N-sum(ranks),'negative 0')

def kernel(a,b,M,lam):
    J3=3*(a*a+b*b)+2*a*b
    cols={}
    for i,j in grid:
        U,V=Q[i],R[j]                           # 3Q, 3R
        Pi=add((3,U),(3,V),(-1,mul(U,V)),(-1,mul(V,U))) # 6 Pi
        Sa=add((2*a,U),(-2*b,V),(b-a,identity(3)))     # 3S
        PiS=mul(Pi,Sa)                          # 18 PiS
        assert mul(Pi,Pi)==add((6,Pi)) and trace(Pi)==12
        assert PiS==mul(Sa,Pi) and trace(PiS)==0
        assert mul(PiS,PiS)==add((18*J3,Pi))
        pi=[3*trace(mul(C,Pi)).integral() for C in B]
        ps=[trace(mul(C,PiS)).integral() for C in B]
        z=[2*int(k==i)-1 for k in n]+[1-2*int(k==j) for k in n]
        assert sum(c*prod(s for s,p in zip(z,e) if p) for e,c in lam.items())==0
        for t in [0,3]:
            for k in n:
                assert prod(z[t+r] for r in n if r!=k)==z[t+k]*sum(z[3-t+r] for r in n)
        for u,v in [(pi,ps),([3*x for x in ps],[J3*x for x in pi])]:
            w=[prod(z[k] for k in S)*(u if len(S)==2 else v)[d%9] for d,(S,c) in enumerate(nodes)]
            assert all(sum(row[k]*w[k] for k in NN)==0 for row in M)
            assert insert(dict(enumerate(w)),cols)
    assert len(cols)==18
    print('Kernel: all 18 rational sum/difference directions independent and annihilated. Lambda vanishes on all nine sign patterns.')

if __name__=='__main__':
    groups=direct_basis()
    for a,b in ((5,2),(1,1)):
        M,den=unpack(a,b)
        lam=check_polynomial(a,b,M,den)
        kernel(a,b,M,lam)
        compressed(M,groups)
