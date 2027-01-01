"""Tests of the equilibrium obstruction on finite instances.
The scripts check hypotheses and intermediate identities. The planar bath
theorem used in the asymptotic argument is an external mathematical input.
"""
from pathlib import Path
import json,math
from itertools import product
import numpy as np
from scipy.linalg import expm,eigh
from scipy.special import xlogy,logsumexp
from unresolved import lindblad
ROOT=Path(__file__).resolve().parents[1]
def adj(A):return A.conj().T
def prod(A):return A@adj(A)
def norm(A):return float(np.linalg.norm(A))
def comm(A,B):return A@B-B@A
def rand(r,n,d):return r.normal(size=(n,d))+1j*r.normal(size=(n,d))
def Hrand(r,d):
    A=rand(r,d,d)
    return (A+adj(A))/(2.5*math.sqrt(d))
I,X,Y,Z=(np.array(a,dtype=complex) for a in
    ([[1,0],[0,1]],[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]))
def tensor(*f):
    t=np.array(1.)
    for a in f:t=np.kron(t,a)
    return t
def thermal(H):
    p,u=eigh(H)
    z=logsumexp(-p)
    return (u*np.exp(-p-z))@adj(u),float(z)
def diagonal_D(p,B,z):
    return float(np.sum(xlogy(p,p))+np.dot(p,B.diagonal().real)+z)
def local_sum(rng):
    # Ring of eight spins. Conditioning on 3 and 7 leaves two triples.
    # Compute with full restricted matrices, including terms meeting a boundary.
    d=256
    states=np.array(list(product([0,1],repeat=8)))
    H=np.zeros((d,d),complex)
    for j in range(8):
        local=Hrand(rng,4)
        sites=[j,(j+1)%8]
        labels=2*states[:,sites[0]]+states[:,sites[1]]
        other=states[:,[x for x in range(8) if x not in sites]]@(2**np.arange(6))
        H+=local[labels[:,None],labels[None,:]]*(other[:,None]==other[None,:])
    _,z=thermal(H)
    rows=[]
    for variant in range(3):
        if variant==0:
            p=np.exp(-H.diagonal().real-logsumexp(-H.diagonal().real))
        elif variant==1:
            p=rng.random(d)**3;p/=p.sum()
        else:
            p=np.zeros(d);p[rng.integers(0,d)]=1.
        cost=diagonal_D(p,H,z)
        drop=term=err=0.
        postF=z
        for bits in product([0,1],repeat=2):
            ix=np.flatnonzero(np.all(states[:,[3,7]]==bits,axis=1))
            K=H[np.ix_(ix,ix)]
            A=np.einsum('aibi->ab',K.reshape(8,8,8,8))/8
            B=np.einsum('iaib->ab',K.reshape(8,8,8,8))/8
            scalar=K.trace()/64
            A-=np.eye(8)*scalar.real
            assert norm(np.kron(A,np.eye(8))+np.kron(np.eye(8),B)-K)<1.e-12
            ga,za=thermal(A);gb,zb=thermal(B)
            w=p[ix].sum()
            # Check center commutators even on exterior words of probability zero.
            for c,Q,g,zq in [(1,A,ga,za),(5,B,gb,zb)]:
                P=tensor(I,np.diag([1.,0.]),I)
                net=comm(H,np.diag(1.-states[:,c]))
                center=comm(Q,P)
                expected=np.kron(center,np.eye(8)) if c==1 else np.kron(np.eye(8),center)
                err=max(err,norm(net[np.ix_(ix,ix)]-expected),norm(net[ix][:,np.setdiff1d(np.arange(d),ix)]))
                if w>0:
                    marginal=(p[ix]/w).reshape(8,8).sum(axis=(1 if c==1 else 0))
                    loss=diagonal_D(marginal,Q,zq)
                    term+=w*loss
                    ell=float(eigh(g,eigvals_only=True)[0])
                    assert norm(center)*ell<=2*math.sqrt(2*max(0.,loss))+1.e-11
            if not w:continue
            drop+=w*diagonal_D(p[ix]/w,K,za+zb)
            postF+=w*(math.log(w)-za-zb)
            assert norm(np.kron(ga,gb)-thermal(K)[0])<1.e-11
        assert drop>=term-1.e-11 and cost>=drop-1.e-11
        assert err<1.e-11 and abs(cost-drop-postF)<1.e-11
        rows.append(dict(input=['optimal_diagonal','correlated','point_mass'][variant],cost=cost,
                         drop=drop,conditional_sum=term,post_cost=postF,max_center_error=err))
    return rows

def seams(L,w):
    """Map each seam cell once. Test every oriented max-norm-one bond."""
    W=math.ceil(math.sqrt(6*(w+1)))
    xyz=np.array(list(product(range(L),repeat=3)),int)
    xyz=xyz[((xyz<=w)|(xyz>=L-1-w)).any(axis=1)]
    fiber=(xyz[:,:2]-xyz[:,2:3])%L
    count=np.zeros((L,L),int)
    slots=np.zeros_like(fiber)
    lookup=np.full((L,L,L),-1,dtype=int)
    for k,((x,y,z),(u,v)) in enumerate(zip(xyz,fiber,strict=True)):
        slots[k]=divmod(count[u,v],W)
        count[u,v]+=1;lookup[x,y,z]=k
    sites=W*fiber+slots
    assert count.max()<=6*(w+1) and len(np.unique(sites,axis=0))==len(sites)
    bonds=maximum=0
    for dx in product([-1,0,1],repeat=3):
        if dx==(0,0,0):continue
        j=lookup[tuple(((xyz+dx)%L).T)]
        ok=j>=0
        bonds+=int(ok.sum())
        diff=abs(sites[ok]-sites[j[ok]])
        maximum=max(maximum,int(np.minimum(diff,W*L-diff).max()))
    assert maximum<=3*W-1
    return dict(L=L,w=w,W=W,seam_cells=len(sites),max_fiber=int(count.max()),
                oriented_bonds=bonds,max_new_span=maximum)

def bitswap(v,a,b):
    # LSB indexing.
    j=np.arange(v.size)
    mask=((j>>a)^(j>>b))&1
    return v[j^(mask<<a)^(mask<<b)]
def word(v,s):
    # XZ convention, Z applied first.
    j=np.arange(v.size)
    u=0;sign=np.ones(len(v),int)
    for a,op in s.items():
        if op in ['X','Y']:u|=1<<a
        if op in ['Y','Z']:sign*=1-2*((j>>a)&1)
    return (sign*v)[j^u]*(1j**sum(c=='Y' for c in s.values()))
def rotate(v,n):
    # Right shift first register, then Hadamards, then CZ on each cyclic edge.
    j=np.arange(v.size);mask=(1<<n)-1;y=j&mask
    src=(j&~mask)|(y>>1)|((y&1)<<(n-1))
    v=v[src]
    for i in range(n):
        v=(word(v,{i:'Z'})+word(v,{i:'X'}))/math.sqrt(2)
    for i in range(n):
        v*=1-2*((j>>i)&(j>>((i+1)%n))&1)
    return v
def chart(n,rng):
    # Source QCA shifts by one, Hadamard, CZ chain. Across a cut the first
    # and last registers need not have the same boundary convention.
    def image(j,c):
        h=(j+1)%n
        if c=='X':return {h:'Z'},1
        return {j:'Z',h:('X' if c=='Z' else 'Y'),(h+1)%n:'Z'},(1 if c=='Z' else -1)
    def gate(v,j):
        # The conjugated SWAP as a four-term sum.
        ret=v.copy()
        for c in 'XYZ':
            ops,sgn=image(j,c);ops[n+j]=c
            ret+=sgn*word(v,ops)
        return ret/2
    def swaps(v):
        for j in range(n):v=bitswap(v,j,n+j)
        return v
    def W(v,cut,reverse=False):
        sites=range(2,n-2) if cut else range(n)
        if not reverse:v=swaps(v)
        for j in (reversed(sites) if reverse else sites):v=gate(v,j)
        return swaps(v) if reverse else v
    def energy(v):
        return sum(word(v,image(j,'Z')[0]) for j in range(n))
    err=boundary=0.
    for _ in range(2):
        v=rand(rng,4**n,1).ravel();v/=norm(v)
        # Verify the chart against the explicitly implemented physical unitary.
        for j in range(n):
            for op in 'XYZ':
                ops,sgn=image(j,op)
                err=max(err,norm(rotate(word(v,{j:op}),n)-sgn*word(rotate(v,n),ops)))
        for cut in [False,True]:
            x=W(v,cut)
            err=max(err,norm(W(x,cut,True)-v))
            hv=W(energy(x),cut,True)
            for j in range(n):
                for q in (j,n+j):
                    h=W(energy(W(word(v,{q:'Z'}),cut)),cut,True)
                    val=norm(word(hv,{q:'Z'})-h)
                    # Forward first-register Z needs only V_j. An idle-register
                    # Z needs the conjugated SWAPs whose supports touch its site.
                    inside=(2<=j<n-2) if q==j else (4<=j<n-2)
                    if not cut or inside:err=max(err,val)
                    else:boundary=max(boundary,val)
    assert err<1.e-10 and boundary>1.e-4,(n,err,boundary)
    return dict(sites=n,registers=2*n,max_error=err,max_excluded_commutator=boundary)

def components(H,moves):
    v,P=eigh(H)
    # Only for the integer spectra below. Degeneracies partly coincide.
    e=np.rint(v).astype(int)
    assert max(abs(e-v))<1.e-11
    labels=np.unique(e)
    ps=[(int(a),prod(P[:,e==a])) for a in labels]
    for F in moves:
        data={}
        for a,A in ps:
            for b,B in ps:
                data[a-b]=data.get(a-b,0)+A@F@B
        for u,Q in sorted(data.items()):
            if norm(Q)>1.e-10:yield Q*math.exp(-max(0,u)/2)
def seam_channel(rng):
    # One classical control y and two seam spins, in distinct energy bases.
    Hs=[]
    for energies in [[0.,0.,1.,2.],[0.,1.,2.,2.]]:
        u=np.linalg.qr(rand(rng,4,4))[0]
        Hs.append((u*energies)@adj(u))
    Pi=[np.diag([1.,0.]),np.diag([0.,1.])]
    H=sum(np.kron(P,A) for P,A in zip(Pi,Hs,strict=True))
    moves=[np.kron(p,I)/math.sqrt(2) for p in (X,Y,Z)]
    moves+=[np.kron(I,p)/math.sqrt(2) for p in (X,Y,Z)]
    jumps=list(components(H,[np.kron(I,p) for p in moves]))
    separate=[list(components(A,moves)) for A in Hs]
    bulk=[np.kron(p,np.eye(4)) for p in Pi]
    B=lindblad(8,bulk,0*H)
    N=lindblad(8,jumps,0*H)
    err=norm(comm(B,N))
    tau=thermal(H)[0]
    err=max(err,norm((B+N)@tau.ravel(order='F')))
    m=3
    D=rand(rng,m*8,m*8)
    rho=prod(D);rho/=rho.trace()
    # A deliberately nonuniform and correlated reference. No normalization of
    # individual y blocks to maximally mixed marginal is permitted.
    def act(L,x,d):
        data=x.reshape(m,d,m,d).transpose(2,0,3,1).reshape(m*m,d*d)
        return (data@L.T).reshape(m,m,d,d).transpose(1,3,0,2).reshape(m*d,m*d)
    flag=[np.kron(np.eye(m),b) for b in bulk]
    inside=sum(p@rho@p for p in flag)
    branches=[]
    for y in (0,1):
        ix=np.array([8*i+4*y+j for i in range(m) for j in range(4)])
        block=rho[np.ix_(ix,ix)]
        R=np.einsum('iaja->ij',block.reshape(m,4,m,4))
        branches.append(float(norm(R/R.trace()-np.eye(m)/m)))
    err0=0.
    for s in [.2,2.,9.]:
        exact=act(expm(s*N),inside,8)
        actual=act(expm(s*(N+B)),rho,8)
        err=max(err,max(0.,float(np.linalg.norm(actual-exact,ord='nuc'))-2*math.exp(-s)))
        compare=np.zeros_like(exact)
        for y in [0,1]:
            ix=np.array([8*i+4*y+j for i in range(m) for j in range(4)])
            block=rho[np.ix_(ix,ix)]
            Li=lindblad(4,separate[y],0*Hs[y])
            compare[np.ix_(ix,ix)]=act(expm(s*Li),block,4)
        err0=max(err0,norm(exact-compare))
    assert max(err0,err)<2.e-11 and min(branches)>1.e-3
    return dict(joint_jumps=len(jumps),per_branch=list(map(len,separate)),max_algebra_error=err,
                nonuniform_marginals=branches,max_output_error=err0)
def main():
    rng=np.random.default_rng(458691)
    condition=[v for _ in range(2) for v in local_sum(rng)]
    shapes=[seams(L,w) for L in (8,13,32,47) for w in [0,1,2]]
    transfer=[chart(n,rng) for n in (5,6,7)]
    channels=[seam_channel(rng) for _ in range(5)]
    print(condition[:3],transfer,channels[0],sum(x['oriented_bonds'] for x in shapes),flush=True)
    (ROOT/'runs'/'basis.json').write_text(json.dumps(dict(conditional=condition,geometry=shapes,
          swaps=transfer,channels=channels),indent=2,allow_nan=False)+'\n')
if __name__=='__main__':main()
