"""Direct Bell contractions for integer-scaled array examples.
Run python3 -IB shifts_game.py. The only imported local file is shifts_cross.
All gates below are scaled by square roots of integer constants. The state
amplitudes, selected endpoint, numerator, mass and probability use exact integers.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from shifts_cross import add, tr, mult, sq, chi, kron, witness, assembled, F, product

def shift(A,r=0,c=0):
    return {(i+r,j+c):x for (i,j),x in A.items()}

def I(a):
    return {(i,i):1 for i in range(a)}

def weighted_sum(*args):
    return add(*[(1,A) for A in args])

def rows(A,n):
    out = [[] for _ in range(n)]
    for (i,j),x in A.items():
        out[i].append((j,x))
    return out

def dense(A,n,m):
    out = [[0]*m for _ in range(n)]
    for (i,j),x in A.items():
        out[i][j] = x
    return out

def norm2(M):
    return sum(x*x for row in M for x in row if x)

def product_rows(A,X,B,n,m):
    # AXB^t with sparse gates A,B and integer dense X.
    a = rows(A,n)
    b = rows(tr(B),len(X[0]))
    for r in a:
        tmp = [0]*len(b)
        for h,s in r:
            for k,x in enumerate(X[h]):
                if x: tmp[k] += x*s
        out = [0]*m
        for k,y in enumerate(tmp):
            if y:
                for j,t in b[k]:
                    out[j] += y*t
        yield out

def data_parts(Y,U,V,labels,labs,a):
    A = B = D = R = 0
    for (k,t),(l,u) in product(set(labels),set(labs)):
        lhs = [mult({ij:x for ij,x in w.items() if labels[ij[0]]==(k,t)},Y) for w in U]
        rhs = [tr({ij:x for ij,x in w.items() if labs[ij[0]]==(l,u)}) for w in V]
        q = t*u*chi(k,l)
        z = {(i,j):mult(lhs[i],rhs[j]) for i,j in product(range(4),repeat=2)}
        R += sum(q*chi(i^l,j^k)*sq(H) for (i,j),H in z.items())
        if q==1:
            c = weighted_sum(*(z[i,k] for i in range(4)))
            d = weighted_sum(*(z[l,j] for j in range(4)))
            A += sq(c)
            B += sq(d)
            D += sq(add((1,c),(-1,d)))
    N = sq(Y)*a*a
    return F(R,4*N), F(A,16*N), F(B,16*N), F(D,16*N)

def array(parts,s,mu=1):
    R,A,B,D=parts
    return R+8/(s-1)*(A+B)-mu*8/(s*s-1)*D

pauli = [I(2), {(0,1):1,(1,0):1}, {(1,0):1,(0,1):-1}, {(0,0):1,(1,1):-1}]
r = [1,1,-1,1]
def physical(Y,U,V,labels,labs,a,s):
    """Given gates U/sqrt(a), V/sqrt(a), compute original game strategy."""
    part = data_parts(Y,U,V,labels,labs,a)
    B = array(part,s)
    print('R, T^2, Tprime^2, difference^2',*(float(x) for x in part),flush=True)
    print('input s, signed excess, excess without penalty',s,float(B-s),float(array(part,s,0)-s),flush=True)
    # Symmetric doubling, no normalization required until the final quotient.
    n,l = len(labels),len(labs)
    d = n+l
    gates = [weighted_sum(A,shift(B,n,n)) for A,B in zip(U,V)]
    all_labels = labels+labs
    assert all(mult(tr(w),w)==add((a,I(d))) for w in gates)
    Y2 = weighted_sum(shift(Y,0,n),shift(tr(Y),n,0))
    X = kron(d,I(2),Y2)
    assert sq(X)==4*sq(Y)
    # Pauli Bell synthesis. Sign J is diagonal in this output basis.
    D = {(d*(2*i+j)+h,h):x for h,(k,t) in enumerate(all_labels) for (i,j),x in pauli[k].items()}
    b0 = {(d*(2*i+i)+h,h):1 for h in range(d) for i in range(2)}
    S = {(d*(2*j+i)+h,d*(2*i+j)+h):r[k]*t for h,(k,t) in enumerate(all_labels)
         for i,j in product(range(2),repeat=2)}
    assert mult(S,S)==I(4*d)
    G = {}
    for pa,gate in zip(pauli,gates):
        T = kron(2*d,tr(pa),I(2*d))
        G = weighted_sum(G,mult(mult(mult(T,D),gate),tr(mult(T,b0))))
    L = 4*a
    assert mult(tr(G),G)==add((L,I(4*d)))
    g = [{(i,j%(2*d)):x for (i,j),x in G.items() if j//(2*d)==k} for k in range(2)]
    sg = [mult(S,w) for w in g]
    XX = dense(X,2*d,2*d)
    def mixed(i,j):
        F = list(product_rows(g[i],XX,sg[j],4*d,4*d))
        for h in range(4*d):
            for k in range(h+1):
                v = F[h][k]+F[k][h]
                F[h][k] = F[k][h] = v
        return F
    Z = [[0]*(4*d) for _ in range(d)]
    for i,j in product(range(2),repeat=2):
        f = mixed(i,j)
        u = (2*i+j)*d
        for h in range(d):
            Z[h] = [x+y for x,y in zip(Z[h],f[u+h])]
        del f
    # Solve (sI - private transpose)y = Z/L. Then form the actual state,
    # testing the two pure endpoints and both mixed choices independently.
    p,q = s.numerator,s.denominator
    delta = p*p-q*q
    y = [[p*q*Z[h][j]+q*q*Z[j%d][j//d*d+h] for j in range(4*d)] for h in range(d)]
    M = 2*((delta*L)**2*sq(X)+norm2(y))
    N = 0
    bell0 = [[0]*(4*d) for _ in range(d)]
    bell1 = [[0]*(2*d) for _ in range(2*d)]
    for i,j in product(range(2),repeat=2):
        u = (2*i+j)*d
        f = mixed(i,j)
        for h,row in enumerate(f):
            f[h] = [delta*x for x in row]
        for h,row in enumerate(y):
            for k,v in enumerate(row):
                f[h+u][k] += v
                f[k][h+u] += v
        N += norm2(f)
        for h in range(d):
            bell0[h] = [x+v for x,v in zip(bell0[h],f[h+u])]
        for h,row in enumerate(product_rows(tr(g[i]),f,tr(sg[j]),2*d,2*d)):
            bell1[h] = [x+v for x,v in zip(bell1[h],row)]
        del f
    # Symmetric f means the other endpoint and mixed Bell outputs transpose
    # or coincide, both preserving norm. The pair of Bell bras gives 1/2.
    achieved = F(norm2(bell0)*L*L+norm2(bell1),8*N*L*L)
    lower = F(N,16*M)
    normalized = 2*sq(X)*(L*delta)**2
    assert F(N-(4+s)*M,normalized)==B-s
    assert achieved>=lower
    print('physical dimension, benchmark, Rayleigh floor, directly achieved probability',4*d,float((s+4)/16),float(lower),float(achieved))
    print('exact achieved probability',achieved,flush=True)
    return part,F(N,normalized//2),F(M,normalized//2),achieved

def dyadic():
    print('asymmetric example from Schmidt')
    def perm(cols):
        return {(i,j):1 for j,i in enumerate(cols)}
    V = [perm(x) for x in [(0,1,2),(1,0,2),(0,2,1),(1,2,0)]]
    Y = {(0,0):1,(0,1):1,(0,2):1,(1,0):1}
    result = physical(Y,pauli,V,[(0,1),(2,-1)],[(1,1),(2,1),(3,-1)],1,F(3))
    part, N,M,score = result
    assert part==(F(1,4),F(3,16),F(3,8),F(5,16))
    assert (N,M)==(F(795,32),F(121,32))

def exchange(U,m,Y):
    # Read the two label projectors by real normalized exchange eigenbras.
    n = max(i for i,j in U[0])+1
    k = n//2
    assert all(mult(tr(A),A)==add((m*m,I(n))) for A in U)
    H = add((1,I(k)),(-1,shift(I(k),0,k)),(1,shift(I(k),k)),(1,shift(I(k),k,k)))
    U = [mult(H,w) for w in U]
    return Y,U,U[2:]+U[:2],[(0,1)]*k+[(1,-1)]*k,[(2,1)]*k+[(3,1)]*k,2*m*m

def product_example():
    print('rank-two, zero disagreement example')
    x,t,y,u,m = 2021*949,180*949,301*2029,900*2029,2029*949
    def gate(e):
        return {(0,0):x,(1,1):y,(2,1):e*u,(3,0):e*t,(0,2):-t,(1,3):-u,(2,3):e*y,(3,2):e*x}
    args = exchange([gate(1),gate(-1)]+[add((m,I(4)))]*2,m,{(0,0):8,(1,1):3})
    part,N,M,score = physical(*args,F(5733955,10**7)*16-4)
    assert part==(F(439061648812393,270657071865193),F(250826995580625,270657071865193),
           F(250826995580625,270657071865193),F(0))
    assert score>F(5733955,10**7)

def full_example(p,q,mu):
    print('64-coordinate witness, constructed for mu =',mu,flush=True)
    m,W,T,R,D,P,Q = witness()
    scale,apply = assembled(64,m,D,P,Q,p,q,mu)
    v = [1]+[0]*4095
    for _ in range(48):
        x = apply(v)
        divisor = max(map(abs,x))
        v = [(10**14*entry)//divisor for entry in x]
    Y = {divmod(i,64):x for i,x in enumerate(v) if x}
    def gate(e):
        return add((m,T),(e*m,shift(R,64)),(m,shift(I(32),32,64)),(m,shift(I(32),96,96)))
    C = add((1,W),(m,shift(I(96),32,32)))
    args = exchange([gate(1),gate(-1),C,C],m,Y)
    s=F(p,q)
    part,N,M,score = physical(*args,s)
    H_value = 1+4/(s-1)+F(sum(a*b for a,b in zip(v,apply(v))),sq(Y)*scale)
    assert H_value==array(part,s,mu)
    assert H_value>s
    if mu:
        assert score>(4+s)/16
        assert F('0.57349397522550') < score < F('0.57349397522551')
    else:
        assert array(part,s,1)<s

if __name__=='__main__':
    dyadic()
    product_example()
    full_example(32349,6250,1)
    full_example(647,125,0)
    print('All physical calculations passed.')
