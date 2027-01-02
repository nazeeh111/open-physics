"""Finite checks for notes/gauge-new.tex. Run from the project root with ./run."""
import itertools
import numpy as np
import scipy.linalg as la

rng = np.random.default_rng(42202401)
group = list(itertools.permutations(range(3)))
q = len(group)
mul = np.array([[group.index(tuple(x[j] for j in y)) for y in group] for x in group])
inv = mul.argmin(axis=1)
assert np.any(mul != mul.T)
configs = np.array(list(itertools.product(range(q), repeat=3)))
n = len(configs)
ix = np.arange(n)
edges = [(0,1), (1,2), (0,2)]
phase = np.exp(1j*rng.normal(size=n))
def transform(v,g):
    data = configs.copy()
    for i, (a,b) in enumerate(edges):
        if a == v:
            data[:, i] = mul[g, data[:, i]]
        if b == v:
            data[:, i] = mul[data[:, i], inv[g]]
    return data @ np.array([q*q,q,1])
def walk(path):
    y = np.zeros(n,dtype=int)
    for i in path:
        g = configs[:,abs(i)-1]
        y = mul[y, g if i>0 else inv[g]]
    return y
def random_complex(shape):
    return rng.normal(size=shape) + 1j*rng.normal(size=shape)
def size(X):
    return np.max(abs(X))
def pinch(X,x):
    return X * (x[:,None]==x[None,:])
def project(X,T,x):
    return la.solve(pinch(T,x),pinch(X@T,x).conj().T,assume_a="pos").conj().T
def normsq(X,T):
    return np.vdot(X, X@T).real
def commcost(X,T,x):
    return sum(normsq(((x[:,None]==g)*1.0-(x[None,:]==g)*1.0)*X,T)
               for g in np.unique(x))
def diag_project(X,T):
    return np.diag(np.diag(X@T)/np.diag(T))

chord = walk([1,2,-3])
labels = np.array([sum(i==j for i,j in enumerate(p)) for p in group])[chord]
D = np.diag(0.17*labels)
K = []
for v in range(3):
    M = np.zeros((n,n),complex)
    for g,z in enumerate(random_complex(q)):
        M[transform(v,g),ix] += z
    M = (M+M.conj().T)/2
    M = phase[:,None]*M*phase.conj()[None,:]
    if v == 1:
        M *= (chord == 0)[:,None]
    M *= (1.1+0.2*v)/la.norm(M,2)
    K.append(M)
err = max(size(A@B-B@A) for A,B in itertools.combinations(K+[D],2))
E = [la.expm(-A) for A in K]
W = la.expm(-D-sum(K))
W /= np.trace(W)
X = random_complex((n,n))/np.sqrt(n)
worst_ratio = 0.0
prefix_tests = 0
for r in range(3):
    cycle = ([1,2,-3],[2,-3,1],[-3,1,2])[r]
    paths = [cycle[:i] for i in [1,2,3]]
    coords = [walk(path) for path in paths]
    assert len(set(zip(*coords))) == n
    actions = [(r+1)%3,(r+2)%3,None]
    U = la.expm(-D-sum(K[v] for v in range(3) if v != r))
    U /= np.trace(U)
    diag = diag_project(X,U)
    pieces = []
    for x,v in zip(coords, actions):
        T = np.eye(n) if v is None else E[v]
        Y = project(X,T,x)
        err = max(err, size(Y-project(X,U,x)), size(Y-project(Y,T,x)))
        pieces.append(normsq(X-Y,U))
    assert normsq(X-diag,U) <= sum(pieces)+1e-12
    for order in itertools.permutations(range(3)):
        Y = X.copy()
        for i in order:
            v = actions[i]
            T = np.eye(n) if v is None else E[v]
            Y = project(Y,T,coords[i])
        err = max(err,size(Y-diag))
    for path in paths:
        for k in range(1,len(path)+1):
            a = walk(path[:k])
            end = (r+k)%3
            for v in set(range(3))-{r,end}:
                prefix_tests += 1
                err = max(err,size(pinch(K[v],a)-K[v]))
        # Independent direct formula for a right-regular ancillary unitary.
        T = np.zeros_like(W)
        for h in range(q):
            for g in range(q):
                z = mul[h,a] == g
                T += normsq((z[:,None]*1.-z[None,:]*1.)*X,W)*np.eye(n)/q
        err=max(err,abs(T[0,0]-commcost(X,W,a)))
        raw = sum(commcost(X,W,configs[:,abs(e)-1]) for e in path)
        worst_ratio=max(worst_ratio,commcost(X,W,a)/(len(path)*raw))
assert err < 1e-10
print(f"S3 triangle n={n}, prefix tests={prefix_tests}, max identity residual={err:.3g}")
print(f"Maximum sampled path cost / (length times local costs)={worst_ratio:.8f}")
# For each output row, eliminate the best diagonal entry by a Schur complement.
# This checks the weighted comparison on every operator, without sampling X.
scale = 0.
for i in range(n):
    mask = (ix!=i)
    L = W - W[:,i,None]*W[None,i,:]/W[i,i]
    G = np.zeros((n,n))
    for x in configs.T:
        y = (x==x[i])*1.
        G += 1-y[:,None]-y[None,:]+(x[:,None]==x[None,:])*1.
    R = W * G
    val = la.eigvalsh(L[mask][:,mask], R[mask][:,mask],
                      subset_by_index=[n-2,n-2],check_finite=False)[0]
    scale = max(scale,val)
assert 0.0 < scale < np.exp(12)*9
print(f"All {n} rows, largest generalized ratio={scale:.10f}")
# A two-coordinate move can spoil commutation of the two weighted projections.
x = np.array([[0.,1.],[1.,0.]])
z = np.eye(2)
XX = np.kron(x,x)
M = np.kron(x,z)
T = np.eye(4)+0.5*XX
a,b = np.array([0,0,1,1]),np.array([0,1,0,1])
ab=project(project(M,T,a),T,b)
ba=project(project(M,T,b),T,a)
assert size(ab-0.25*M)<1e-12 and size(ba-0.5*np.kron(z,x))<1e-12
print(f"XX negative control, projection commutator max entry={size(ab-ba):g}")
# Single edge with both endpoints. Gauge averaging at either end gives |+><+|.
# Only the six computational projectors enter the resolved thermal bath.
Id = np.eye(q)
A = np.ones((q,q))/q
B = Id-A
J = 1.4
K0 = -J*A
tau = (np.exp(J)*A+B)/(np.exp(J)+q-1)
L = np.zeros((q*q,q*q),complex)
jump_list = []
for e in Id:
    p = np.outer(e,e)
    for d,F in [(-J,A@p@B),(J,B@p@A),(0,A@p@A+B@p@B)]:
        Y = F/np.sqrt(1+np.exp(d))
        jump_list.append(Y)
        G = Y.conj().T@Y
        L += np.kron(Y,Y.conj())-0.5*(np.kron(G,Id)+np.kron(Id,G.T))
assert size(L@tau.flatten())<1e-13
# Arbitrary recovery is upper bounded by the partial transpose trace norm / 2.
for time in [0,20,100]:
    P = la.expm(time*L)
    joint = np.block([[P[:,q*i+j].reshape(q,q) for j in range(2)] for i in range(2)])/2
    ref_pt = joint.reshape(2,q,2,q).transpose(2,1,0,3).reshape(q*2,q*2)
    upper = np.sum(abs(la.eigvalsh(ref_pt)))/2
    print(f"Single edge, time={time}, partial transpose upper bound={upper:.12g}")
assert upper < 0.5000001
# Point evaluation of a coalescing exponential sum by a finite recurrence.
worst=0.
for m in range(2,10):
    for _ in range(32):
        freq = np.r_[rng.normal(size=m-2),0.,1.e-10]
        vals = random_complex(m)
        h = rng.uniform()/m
        z = np.exp(1j*h*freq)
        coeff = np.poly(z)
        observed = np.array([vals@(z**k) for k in range(m+1)])
        worst = max(worst,abs(coeff[::-1]@observed)/max(1.,np.sum(abs(coeff))))
assert worst < 1.e-12
print(f"Exponential recurrence, largest normalized residual={worst:.3g}")
