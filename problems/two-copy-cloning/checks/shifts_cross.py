"""Finite shifts, a separate construction of the two witnesses and the word maps.

Index matrices by their output, input coordinates. Build sparse Kronecker
products literally, then *separately* evaluate the original signed array.
No paper checker, numeric package or private state is imported.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from random import Random

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

def add(*terms):
    out = defaultdict(int)
    for multiplier, matrix in terms:
        for ij, x in matrix.items():
            out[ij] += multiplier*x
    return {ij: x for ij,x in out.items() if x}

def tr(M):
    return {(j,i):x for (i,j),x in M.items()}

def kron(n, A, B):
    return {(i*n+j,r*n+s):x*y for (i,r),x in A.items() for (j,s),y in B.items()}

def mult(A, B):
    by_row = defaultdict(list)
    for (i,j),x in B.items():
        by_row[i].append((j,x))
    out = defaultdict(int)
    for (i,k),y in A.items():
        for j,x in by_row[k]:
            out[i,j] += x*y
    return {ij:x for ij,x in out.items() if x}

def sq(A):
    return sum(x*x for x in A.values())

def chi(i,j):
    return 1 if i == j or 0 in (i,j) else -1

def basis(n):
    return {(i,i):1 for i in range(n)}

def witness():
    # Interleaved selector and exchange. Form W by two rational rotations,
    # using exactly the first 32 columns of its 64-column input space.
    def circle(a, b):
        return b*b-a*a, 2*a*b, a*a+b*b
    x, t, m1 = circle(2,45)
    y, u, m2 = circle(18,25)
    m = m1*m2
    W = add((m,basis(32)),(-m,basis(4)),
        (m2, {(0,0):x,(0,3):t,(2,0):-t,(2,3):x}),
        (m1, {(1,2):y,(1,1):u,(3,2):u,(3,1):-y}))
    assert mult(W,tr(W))==mult(tr(W),W)==add((m*m,basis(32)))
    T = {(i,2*i):1 for i in range(32)}
    R = {(i,2*i+1):1 for i in range(32)}
    D = add((1,mult(tr(T),R)),(1,mult(tr(R),T)))
    P = mult(tr(T),T)
    Q = mult(tr(T),W)
    return m,W,T,R,D,P,Q

def assembled(n,m,D,P,Q,p,q,mu):
    d = p*p-q*q
    scale = d*m*m
    b = 2*mu*q*q
    k = 2*q*(p+q)
    A = add(((k-b)*m*m,P),(k*m,Q),(k*m,tr(Q)))
    I = basis(n)
    H = add((scale,kron(n,D,D)),(1,kron(n,A,I)),(1,kron(n,I,A)),
            (b,kron(n,Q,tr(Q))),(b,kron(n,tr(Q),Q)))
    assert H==tr(H)
    rows = [[] for _ in range(n*n)]
    for (i,j),value in H.items():
        rows[i].append((j,value))
    def apply(vec):
        return [sum(x*vec[j] for j,x in row) for row in rows]
    return scale,apply

def signed(m,W,T,R,Y,mu,s):
    # Complete C by the unused 32 coordinate columns. Suppress the zero
    # padding on the input only. Output is 64+64, labels are eigenvectors
    # of exchange. Applying bras (I,+/-I) and suppressing each 1/sqrt2
    # gives 2*m^2 times each original joint cell. This evaluates every
    # character independently of the row formula and of D0.
    C = add((1,W),(m,{(j,j):1 for j in range(32,64)}))
    assert mult(tr(C),C)==add((m*m,basis(64)))
    def maps(e):
        return [add((m,T),(e*m,R)),add((m,T),(-e*m,R)),C,C]
    overlap = plus = minus = 0
    for (k,t),(l,u) in product([(0,1),(1,-1)], [(2,1),(3,1)]):
        q = t*u*chi(k,l)
        assert q==1
        U = maps(2*k-1)
        V0 = maps(2*l-5)
        V = V0[2:]+V0[:2]
        left = [mult(A,Y) for A in U]
        z = {(i,j):mult(left[i],tr(V[j])) for i,j in product(range(4),repeat=2)}
        overlap += sum(q*chi(i^l,j^k)*sq(Z) for (i,j),Z in z.items())
        a = add(*[(1,z[i,k]) for i in range(4)])
        c = add(*[(1,z[l,j]) for j in range(4)])
        plus += sq(add((1,a),(1,c)))
        minus += sq(add((1,a),(-1,c)))
    mass = sq(Y)*4*m**4
    gamma = 4/(s-1)
    weighted = mu*4/(s+1)+(1-mu)*gamma
    value = F(overlap,4*mass)+F(plus,16*mass)*gamma+F(minus,16*mass)*weighted
    print('original array R, disagreement mass',float(F(overlap,4*mass)),float(F(minus,16*mass)))
    assert minus > 0
    return value

def trial(p,q,mu):
    n = 64
    m,W,T,R,D,P,Q = witness()
    scale,apply = assembled(n,m,D,P,Q,p,q,mu)
    v = [1]+[0]*(n*n-1)
    for _ in range(48):
        x = apply(v)
        divisor = max(map(abs,x))
        v = [(10**14*entry)//divisor for entry in x]
    assert min(v) < 0
    t = sum(a*b for a,b in zip(v,apply(v)))
    N = sum(a*a for a in v)
    s = F(p,q)
    value = 1+4/(s-1)+F(t,N*scale)
    diff = value-s
    print('mu, s, norm^2, t',mu,s,N,t)
    print('excess',diff,'floor',int(diff*10**10),'threshold score',float((s+4)/16))
    Y = {divmod(i,n):x for i,x in enumerate(v) if x}
    assert signed(m,W,T,R,Y,mu,s) == value
    assert diff > F(1,10000)
    return N, int(diff*10**10)

def bounds():
    s,u,w,z = F(648,125),F(179,500),F(64,63),F(11,5)
    gamma = 4/(s-1)
    coeffs = [u+gamma*(1+w+1/w),1/u+gamma/z,1+gamma*(1+1/w+z+1/z)/2]
    slacks = [s-1-gamma-c for c in coeffs]
    print('exact signed upper-bound slacks p, q, d/e',*slacks)
    assert min(slacks)>0
    assert (s+4)/16==F(574,1000)
    assert (4+F(32349,6250))/16==F(57349,100000)
    assert (4+F(647,125))/16==F(5735,10000)
    # Verify the cubic decimal bracket and changes of variable.
    def cubic(x): return x**3-14*x*x+47*x-26
    a = F(5748151562,10**10)
    assert cubic(16*a)<0<cubic(16*(a+F(1,10**10)))
    assert all(cubic(x+4)==x**3-2*x*x-17*x+2 for x in range(4))
    assert F(7,486)*F(22,7)**2<F(15,100)
    assert F(7,3)==4*F(2,4)+4*F(2,24)

I = basis
rng = Random(130431)

def shift(A,r=0,c=0):
    return {(i+r,j+c):x for (i,j),x in A.items()}

def weighted_sum(*args):
    return add(*[(1,A) for A in args])

def rotation(n,i,j,a,b):
    u,v=F(b*b-a*a,b*b+a*a), F(2*a*b,b*b+a*a)
    U = I(n)
    U[i,i]=U[j,j]=u
    U[i,j],U[j,i]=-v,v
    assert mult(tr(U),U)==I(n)
    return U

def orth(n):
    A=I(n)
    for j in range(n+1):
        p,q=rng.sample(range(n),2)
        A=mult(rotation(n,p,q,rng.choice([-1,1,2]),rng.choice([3,4])),A)
    return A

# The element x = 2*cos(pi/9) obeys x^3 = 3x+1.
def plus(*args): return tuple(sum(t) for t in zip(*args))
def sc(k,A): return tuple(k*a for a in A)
def mul(A,B):
    c=[F(0)]*5
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            c[i+j]+=a*b
    for j in (4,3):
        c[j-2]+=3*c[j]
        c[j-3]+=c[j]
    return tuple(c[:3])

def sine_exact():
    # a_j = sin(theta)*sqrt(2/9)*U_j, U_j Chebyshev recurrence on x/2.
    zero,one,x = (0,0,0),(1,0,0),(0,1,0)
    poly=[one,x]
    while len(poly)<9:
        poly.append(plus(mul(x,poly[-1]),sc(-1,poly[-2])))
    assert poly[8]==zero
    squared_unit = sc(F(1,18),(4,0,-1))
    A=mul(squared_unit,plus(*(mul(y,y) for y in poly[:8])))
    B=mul(squared_unit,plus(*(mul(y,z) for y,z in zip(poly[:7],poly[1:8]))))
    assert A==one and B==sc(F(1,2),x)
    print('n=8 sine weight sum of squares and nearest-neighbor sum exactly 1 and cos(pi/9)')

def row(r):
    # Noncommuting W_i^t and a nonzero defect. Append the defect to the
    # first component. The new input columns land in the unused second half
    # of the second component.
    u,v = orth(r),orth(r)
    s,t=[F(3,5),F(5,13),F(7,25)],[F(4,5),F(12,13),F(24,25)]
    b,c=[F(4,5),F(3,5),F(5,13)],[F(3,5),F(4,5),F(12,13)]
    D=lambda f: {(i,i):f(i) for i in range(r)}
    A=mult(u,D(lambda i:s[i]))
    B=mult(v,D(lambda i:t[i]*b[i]))
    T=D(lambda i:t[i]*c[i])
    assert mult(A,B)!=mult(B,A)
    R=[weighted_sum(A,shift(T,r)),weighted_sum(B,shift(I(r),r,r))]
    assert weighted_sum(*(mult(tr(w),w) for w in R))==I(2*r)
    roots={( ):I(2*r)}
    mutation_caught=0
    for depth in range(8):
        for word in product(range(2),repeat=depth):
            if word:
                roots[word]=mult(R[word[-1]],roots[word[:-1]])
        here=[w for w in roots if len(w)==depth]
        assert weighted_sum(*(mult(tr(roots[w]),roots[w]) for w in here))==I(2*r)
        if depth>0:
            prev=[w for w in roots if len(w)==depth-1]
            for i in range(2):
                true=weighted_sum(*(mult(tr(roots[(i,)+w]),roots[w]) for w in prev))
                wrong=weighted_sum(*(mult(tr(roots[w+(i,)]),roots[w]) for w in prev))
                assert true==tr(R[i])
                assert {(a,b):v for (a,b),v in true.items() if a<r and b<r}==tr([A,B][i])
                mutation_caught+=true!=wrong
    assert mutation_caught==12
    print('row dimension, words, wrong-order detections at depth 2-7',r,len(roots),mutation_caught)

if __name__=='__main__':
    sine_exact()
    row(2)
    row(3)
    bounds()
    assert trial(32349,6250,1)==(11778367955905973535586308415,1157892)
    assert trial(647,125,0)==(11804356652520907987768016976,1338560)
    print('Both full signed-array evaluations exactly equal the Kronecker evaluations.')
