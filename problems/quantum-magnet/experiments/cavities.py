"""Geometry and thermal projection tests for the weak-perturbation proof."""
from itertools import product
import numpy as np
import scipy.linalg as la
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

def lattice(L):
    vertices = np.arange(L**3,dtype=np.int32).reshape((L,L,L))
    n = vertices.size
    start = np.tile(vertices.reshape(-1),3)
    end = np.concatenate([np.roll(vertices,-1,a).reshape(-1) for a in range(3)])
    def incidence(clusters):
        groups=[np.asarray(list(c),dtype=int) for c in clusters if len(c)]
        mask = np.ones(3*n,bool)
        for g in groups:
            mask[g]=False
        mat = csr_matrix((np.ones(mask.sum(),np.uint8),(start[mask],end[mask])),shape=(n,n))
        number,labels = connected_components(mat,directed=False)
        adj={i:set() for i in range(number+len(groups))}
        for i,g in enumerate(groups):
            for x in np.unique(np.r_[labels[start[g]],labels[end[g]]]):
                adj[x].add(i+number)
                adj[i+number].add(x)
        root=labels[0]
        seen={root}
        todo=[root]
        while todo:
            v=todo.pop()
            todo.extend(adj[v]-seen)
            seen.update(adj[v])
        assert len(seen)==len(adj)
        return adj, number, root, sum(map(len,adj.values()))//2-len(adj)+1
    def shell(c,k):
        y,x,z=np.indices(vertices.shape)
        inside=np.maximum.reduce([abs(y-c[0]),abs(x-c[1]),abs(z-c[2])])<=k
        inside=inside.flatten()
        return np.flatnonzero(inside[start]!=inside[end])
    return shell,incidence

shell,incidence=lattice(14)
a,b=shell((3,3,3),0),shell((10,10,10),0)
counts={}
for j in range(4096):
    g=[v[(j & (1 << np.arange(s,s+6)))!=0] for v,s in [(a,0),(b,6)]]
    A,number,r,cycles=incidence(g)
    assert cycles==0
    assert number==1+sum(len(c)==6 for c in g)
    counts[number]=counts.get(number,0)+1
print("All 4096 masks, numbers with each surviving component count",counts)
s,h=lattice(57)
c=(15,15,15)
g=[s(c,5),s(c,0),s((38,38,38),0)]
A,number,r,cycles=h(g)
assert cycles==0 and number==4 and A[r]=={number,number+2}
assert len(A[number]&A[number+1])==1 and not (A[number+1]&A[number+2])
print("Nested shells and distant sibling, sizes",list(map(len,g)),"components",number)
s,h=lattice(12)
n=12**3
sheets=[np.arange(k,n,12)+2*n for k in [1,7]]
A,number,r,cycles=h(sheets)
assert cycles==1
print("Two winding sheets violate the box hypothesis, incidence cycle rank",cycles)

# Two chains with a common initial vertex 0: 0-1-2-3-4 and 0-5-6-7-8.
# Each second edge is defective. Endpoints 1,2 and 5,6 form the two blocks.
# The gauges at 3,4,7,8 are separate children.
rng=np.random.default_rng(3879)
n=256
idx=np.arange(n)
one=np.eye(n,dtype=complex)
def X(i):
    return one[idx^i]
def Z(i):
    return np.diag(np.where((idx&i)>0,-1.,1.))
def mx(A):
    return np.max(abs(A))
def pin(A,i):
    signs=np.array([(int(x&i).bit_count()%2) for x in idx])
    return A*(signs[:,None]==signs[None,:])
def shift(A,k):
    j=idx^k
    return A[j][:,j]
def move(A,k):
    return (A+shift(A,k))/2
def E(A,coords,gens):
    for k in coords:
        A=pin(A,k)
    for k in gens:
        A=move(A,k)
    return A
def Q(A,W,coords,gens):
    Y=E(A@W,coords,gens)
    T=E(W,coords,gens)
    return la.solve(T,Y.conj().T,assume_a='pos').conj().T
def cost(A,W):
    return np.vdot(A,A@W).real
H0=-0.43*X(1+16)
def block(j):
    # A spin on a defective edge feels a weak, noncommuting Y,Z field.
    return (-.27*X(3*j)-.44*X(6*j)+.08*Z(2*j)+.13j*X(2*j)@Z(2*j)
            -.61*X(12*j)-.69*X(8*j))
HA,HB=map(block,[1,16])
assert mx(HA@HB-HB@HA)+mx(H0@HA-HA@H0)+mx(H0@HB-HB@H0)<1.e-12
assert mx(HA@X(2)-X(2)@HA)>0.01
U=la.expm(-HA-HB)
W=la.expm(-HA-HB-H0)
def branch(A,W,j):
    return Q(A,W,[j,2*j,4*j,12*j],[3*j,6*j,2*j,12*j,8*j])
O=(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))/np.sqrt(n)
test=0.
for j,H in [(1,HA),(16,HB)]:
    test=max(test,mx(branch(O,U,j)-branch(O,la.expm(-H),j)))
    test=max(test,mx(branch(move(O,17),U,j)-move(branch(O,U,j),17)))
    # Directly check the two weighted descendants after deleting the parent.
    M=la.expm(.61*X(12*j)+.69*X(8*j))
    def first(A):
        return Q(A,M,[4*j],[12*j])
    def second(A):
        return Q(A,M,[12*j],[8*j])
    def own(A):
        return pin(pin(A,j),2*j)
    def own_moves(A):
        return move(move(move(A,3*j),6*j),2*j)
    projs=[first,second,own,own_moves]
    for a,b in product(projs,repeat=2):
        test=max(test,mx(a(b(O))-b(a(O))))
    out=own_moves(own(second(first(O))))
    test=max(test,mx(out-branch(O,M,j)))
P=branch(O,U,1)
S=branch(O,U,16)
joint=branch(P,U,16)
test=max(test,mx(branch(S,U,1)-joint))
test=max(test,mx(joint-one*np.trace(O@U)/np.trace(U)))
assert cost(O-joint,U)<cost(O-P,U)+cost(O-S,U)+1.e-11
assert test<2.e-12
print(f"Two-branch, eight-edge quantum test, max entry residual {test:.3g}")
unsafe=mx(branch(branch(O,W,1),W,16)-branch(branch(O,W,16),W,1))
assert unsafe>.001
print(f"Without deleting root term the two projections differ by {unsafe:.6g}")
