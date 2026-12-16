"""Exact finite checks for Local recovery of Wilson observables."""
from itertools import product
from math import prod

# C6 over C2. Two disjoint oriented six-face stars and one flat
# vertex coboundary supply the three C3 coordinates of each lift.
G = list(product(range(3), repeat=3))
signs = (1,-1,1,-1,1,-1)
def faces(x):
    return tuple((a+2*e*x)%6 for a,e in zip((0,0,1,4,0,2),signs))

def W(u):
    return prod((16,8,2,1,2,8)[a] for x in u[:2] for a in faces(x))

def swap(pair, wrong=False):
    u,v = pair
    c = (v[0]-u[0])%3
    b = (c,0,int(c!=0))
    return (tuple((x+y)%3 for x,y in zip(u,b)),
            tuple((x+(1 if wrong else -1)*y)%3 for x,y in zip(v,b)))

pairs = list(product(G,G))
assert len(set(map(swap,pairs)))==len(pairs)
assert len(set(map(W,G)))>1
for u,v in pairs:
    r,s = swap((u,v))
    assert faces(r[0])==faces(v[0]) and faces(s[0])==faces(u[0])
    assert (r[1],s[1])==(u[1],v[1]) and W(r)*W(s)==W(u)*W(v)
bad = sum(swap((u,v),True)[1][0]!=u[0] for u,v in pairs)
nonsquare = sum(swap(swap(p))!=p for p in pairs)
assert bad and nonsquare
print(len(pairs),bad,nonsquare)

# Gaussian integer matrices, encoded by 4-by-4 real integer matrices.
def mat(r,i=(0,0,0,0)):
    return tuple(tuple(r[2*(a%2)+b%2] if a//2==b//2
            else (1 if a>=2 else -1)*i[2*(a%2)+b%2]
            for b in range(4)) for a in range(4))

def mul(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(row,col))
            for col in zip(*B)) for row in A)

def adj(A):
    return tuple(zip(*A))

def tr(A):
    return (A[0][0]+A[1][1], A[2][0]+A[3][1])

Id = mat((1,0,0,1))
def times(*xs):
    r = Id
    for x in xs:
        r = mul(r,x)
    return r

def board(A):
    p,q = tr(times(A,adj(A),A,adj(A)))
    assert q==0 and p>=0
    return p

nmid = nword = 0
for t in [(4,1,1,3),(1,2,2,1),(1,1,1,1)]:
    T = mat(t)
    ks = []
    for B in [mat((1,0,0,0),(0,1,0,0)),mat((3,1,0,2),(1,-1,1,0)),
              mat((2,3,-1,1),(2,3,-1,1))]:
        K = [times(*([T]*x+[B]+[T]*(11-x))) for x in range(12)]
        d = [board(A) for A in K]
        for j in range(1,11):
            assert d[j]**2 <= d[j-1]*d[j+1]
            if 3 < j < 9:
                assert d[j] <= max(d[3*(j//3)],d[3*(j//3)+3])
            nmid += 1
        ks += [K[2],K[5]]
    estimates = list(map(board,ks))
    for a,b,c,d in product(range(len(ks)),repeat=4):
        p,q = tr(times(ks[a],ks[b],ks[c],ks[d]))
        assert (p*p+q*q)**2 <= prod(estimates[j] for j in [a,b,c,d])
        nword += 1
A = mat((1,0,0,0),(0,1,0,0))
AT = mat((1,0,0,0),(0,0,1,0))
assert tr(times(A,AT,A,AT))==(0,0)
assert tr(times(A,A,A,A))==(1,0) and board(A)==4
print(nmid,nword,"adjoint control passed")

def face(vs):
    return {tuple(sorted((a,b))) for a,b in zip(vs,vs[1:]+vs[:1])}

for R in (1,2,5,10,30,100):
    L = 4*R+10
    corners = [(0,0),(1,0),(1,1),(0,1)]
    def rim(z):
        return [(x,y,z) for x,y in corners]
    ends = [face(rim(z)) for z in (0,L)]
    walls = []
    for z in range(L):
        a,b = rim(z),rim(z+1)
        for i in range(4):
            walls.append(face([a[i-1],a[i],b[i],b[i-1]]))
    path = [ends[0]]+walls[::4]+[ends[1]]
    crossed = {next(iter(g & h)) for g,h in zip(path,path[1:])}
    counts = {}
    for f in ends+walls:
        for e in f:
            counts[e] = 1+counts.get(e,0)
        assert len(f & crossed)%2 == int(f in ends)
    F = len(ends+walls)
    assert len(crossed)==L+1 and F==4*L+2
    assert len(counts)==2*F and set(counts.values())=={2}
print("prism path and parity passed")


# C6, projection to C2. L(k) is twice the normalized Wilson cost.
L = [0,1,3,4,3,1]
assert min(L[k]+L[(k+b)%6] for k in range(6) for b in (2,4)) == 2
tests = strict = 0
for p in product(range(6),repeat=3):
    for b in (2,4):
        v = [(k+b)%6 for k in p]
        assert tuple((k-b)%6 for k in v)==p
        delta = sum(L[r]-L[k] for k,r in zip(p,v))
        alpha = 6-2*sum(L[k] for k in p)
        assert delta >= alpha
        tests += 1
        strict += int(alpha>0)

# C2, negating a corner edge. First three faces belong to B.
U = (1,1,1,-1,-1,-1)
V = tuple(-p for p in U)
cost = lambda f: sum(1-x for x in f)
assert cost(V[:3])-cost(U[:3])==6
assert cost(V)-cost(U)==0
print(tests,strict,"free and exterior control passed")
