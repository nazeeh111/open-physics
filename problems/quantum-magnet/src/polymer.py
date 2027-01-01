"""Finite tests of the history sampler and coherent initialization.

These exercise parts of the construction, not a large three-dimensional code.
The matrix example uses (four data qubits from the cooling study, pin a, pin b).
"""
from pathlib import Path
from itertools import product
import math,json
import numpy as np
from scipy.linalg import expm,polar,eigh
from scipy.sparse import csr_matrix,diags
from quantum import X,Y,Z,I,op,tensor,encoded
from tetra import corrections
from unresolved import kms
ROOT=Path(__file__).resolve().parents[1]
def adj(x):return x.conj().T
def norm(x):return float(np.linalg.norm(x))
def herm(x):return (x+adj(x))/2
def root(x):
    d,u=eigh(herm(x));assert d.min()>0
    return (u*np.sqrt(d))@adj(u)
def prod(x):return x@adj(x)
def comp(s,e):
    ans=[]
    while s:
        a=s&-s
        while True:
            g=a
            for u in e:
                if u&a:g|=u&s
            if a==g:break
            a=g
        s^=a;ans.append(a)
    return ans
def history_tests():
    # Independent violation bits, majority on triples, correction c=s+BR(s).
    # D=I, T=B is repetition. The seven variables of one constraint form a clique.
    edges=[]
    for start,size in [(0,9),(9,3)]:
        for j in range(size//3):
            edges.append((7<<(start+3*j))|(7<<(13+start+3*j))|(1<<(start+size+j)))
    def hist(s):
        v=s
        for start,size in [(0,9),(9,3)]:
            t=0
            for j in range(size//3):
                u=(s>>(3*j))&7
                b=int(u.bit_count()>=2)
                c=u^(7*b)
                assert u==c^(7*b)
                v|=c<<(13+start+3*j)
                t|=b<<j
            assert 2*t.bit_count()<=s.bit_count()
            v|=t<<(start+size)
            s=t
        return v
    lookup={hist(s):s for s in range(512)}
    assert len(lookup)==512
    objects=set();counts=[]
    for h,s in lookup.items():
        parts=comp(h,edges)
        assert sum(lookup[t] for t in parts)==s
        assert all(lookup[t].bit_count()>=4 for t in parts if t&(1<<12))
        objects.update(parts);counts.append(len(parts))
    rebuilt=set()
    def rec(h,active):
        assert h not in rebuilt
        rebuilt.add(h)
        for j,x in enumerate(active):
            new=[y for y in active[j+1:] if not(x&y) and not any(x&e and y&e for e in edges)]
            rec(h|x,new)
    rec(0,sorted(objects))
    assert rebuilt==set(lookup)
    rng=np.random.default_rng(2747656)
    z=[]
    for _ in range(6):
        weights=rng.uniform(.4,1.2,size=9)
        value=sum(math.exp(-sum(weights[i] for i in range(9) if (h>>i)&1)) for h in sorted(rebuilt))
        z.append(float(abs(value-np.prod(1+np.exp(-weights)))))
    return dict(histories=len(lookup),connected=len(objects),independent=len(rebuilt),
                max_partition_error=max(z),max_components=max(counts))
def sub(A):
    T=A
    while True:
        yield T
        if not T:return
        T=(T-1)&A
def difference(data,A):
    return sum((-1)**((A^B).bit_count())*data[B] for B in sub(A))

def exact_sampler(b=1.6,lam=.003,p=.18):
    d=64;ident=np.eye(d,dtype=complex)
    stabilizers=[tensor(u,I,I) for u in [tensor(X,X,X,I),tensor(Y,Y,I,X),tensor(Z,I,Y,Y),tensor(I,Z,Z,Z)]]
    stabilizers.extend([tensor(np.eye(16),Z,I),tensor(np.eye(16),I,Z)])
    H0=sum((ident-x)/2 for x in stabilizers)
    anc0=np.array([1.,0.])
    qubit=encoded('tetra').reshape(2,16).T*math.sqrt(2)
    us=[]
    for j in range(32):
        u=op(corrections[j>>2],4)@qubit
        a=(X if j&2 else I)@anc0;c=(X if j&1 else I)@anc0
        us.append(np.stack([tensor(u[:,k],a,c) for k in (0,1)],axis=1))
    U=np.hstack(us)
    assert norm(adj(U)@U-ident)<1.e-11
    diag=adj(U)@H0@U
    energies=np.rint(diag.diagonal()[::2].real)
    assert norm(diag-np.diag(energies.repeat(2)))<1.e-11
    # Sixteen possible corrections for one data site and the two pins.
    Reps=np.zeros((32,32,2,2),complex)
    for site1 in (0,1,16,17):
        for a,c in product((I,X),repeat=2):
            fault=tensor(op(site1,4),a,c)
            blocks=(adj(U)@fault@U).reshape(32,2,32,2).transpose(0,2,1,3)
            for s in range(32):
                t=int(np.argmax(np.sum(abs(blocks[:,s])**2,axis=(1,2))))
                assert norm(Reps[t,s])<1.e-11
                Reps[t,s]=blocks[t,s]
                assert norm(prod(Reps[t,s])-I)<1.e-10
    # Interaction neighborhoods give an edge (0,1) and path (2,3,4).
    edits=[tensor((op(1,4)+.4*op(16,4))/math.hypot(1,.4),I,I),tensor(op(17,4),I,I),
           tensor(np.eye(16),X,I),tensor(np.eye(16),Y,X),tensor(np.eye(16),I,Y)]
    edits=[lam*u for u in edits]
    links=[3,12,24];n=1<<len(edits)
    W=[];Q=[];f=[];logs=[];Z0=[];positive=1.e9
    eg=expm(b*H0/2);egm=expm(-b*H0/2)
    def local_reduce(A):
        # Independently form local inverse polar factors.
        out=ident.copy()
        for g in comp(A,links):
            dims=[16,2,2]
            active=[0] if g&3 else [i for i,msk in ((1,12),(2,24)) if g&msk]
            first,last=active[0],active[-1]
            l=math.prod(dims[:first]);d0=math.prod(dims[first:last+1]);r=math.prod(dims[last+1:])
            def block(M):
                return np.einsum('aibajb->ij',M.reshape(l,d0,r,l,d0,r))/(l*r)
            q=block(Q[g]);h=block(H0)
            U0,_=polar(root(q)@expm(-b*h/2))
            out=out@tensor(np.eye(l),adj(U0),np.eye(r))
        return out
    residuals={k:0. for k in ('factor','projected','log','polar','coherent','normalized','thermal')}
    ps=[];reconstructed=np.zeros_like(ident)
    for A in range(n):
        H=H0+sum(v for j,v in enumerate(edits) if A>>j&1)
        P=herm(eg@expm(-b*H)@eg)
        Z0.append(P);W.append(difference(Z0,A))
        q=herm(sum(p**(-B.bit_count())*W[B] for B in sub(A)))
        Q.append(q)
        separate=ident.copy()
        for g in comp(A,links):separate=separate@Q[g]
        residuals['factor']=max(residuals['factor'],norm(separate-q))
        for i in range(5):
            if not A>>i&1:continue
            k=eigh(q,Q[A^(1<<i)],eigvals_only=True)
            positive=min(positive,float(k[0]))
            assert k[0]>.5 and k[-1]<1.5,k
        Y0=root(q)
        signs=adj(U)@q@U
        vals=signs.diagonal().real.reshape(32,2).mean(axis=1)
        f.append(vals)
        for s in range(32):
            residuals['projected']=max(residuals['projected'],norm(signs[2*s:2*s+2,2*s:2*s+2]-vals[s]*I))
        logs.append(difference(np.log(np.array(f)),A))
        total=sum(logs[g] for g in sub(A) if len(comp(g,links))==1)
        residuals['log']=max(residuals['log'],norm(np.broadcast_to(total,vals.shape)-np.log(vals)))
        # Rebuild the matrix through a single Pauli action per syndrome change.
        blocks=(adj(U)@Y0@U).reshape(32,2,32,2).transpose(0,2,1,3)
        coefs=(blocks*Reps.conj()).sum(axis=(2,3))/2
        made=Reps*coefs[:,:,None,None]
        residuals['coherent']=max(residuals['coherent'],norm(blocks-made))
        residuals['normalized']=max(residuals['normalized'],norm((abs(coefs)**2).sum(axis=0)-vals))
        polar_inverse=local_reduce(A)
        direct,_=polar(Y0@egm)
        residuals['polar']=max(residuals['polar'],norm(polar_inverse-adj(direct)))
        prepared=polar_inverse@U@made.transpose(0,2,1,3).reshape(d,d)
        weight=p**A.bit_count()*(1-p)**(5-A.bit_count())
        reconstructed+=weight*prod(prepared*np.exp(-b*energies.repeat(2)/2))
        ps.append(weight*vals*np.exp(-b*energies))
    exact=expm(-b*(H0+sum(edits)))
    residuals['thermal']=norm(reconstructed-exact)/norm(exact)
    assert max(residuals.values())<2.e-8,residuals
    target=exact/np.trace(exact)
    without=sum(p**A.bit_count()*(1-p)**(5-A.bit_count())*prod(root(q)@egm) for A,q in enumerate(Q))
    polar_loss=norm(target-without/np.trace(without))
    # Syndrome coherence of the auxiliary state through insertion and recovery.
    enc=adj(U)@target@U
    res=np.einsum('aibi->ab',enc.reshape(32,2,32,2))
    bell=np.eye(2).ravel()/math.sqrt(2)
    mixed=np.kron(res,np.outer(bell,bell))
    rot=np.kron(U,I);phys=rot@mixed@adj(rot);back=adj(rot)@phys@rot
    assert norm(back-mixed)<1.e-10
    dropping=norm(res-np.diag(res.diagonal()))
    assert dropping>1.e-5 and polar_loss>1.e-7
    # Seven nonempty tetrahedral syndromes are mutually incompatible.
    # Their seven presence variables plus two pins and five subset bits give 14.
    pi=np.array(ps).ravel();pi/=pi.sum()
    edges=[]
    for A,s in product(range(n),range(32)):
        i=32*A+s
        other=[32*(A^(1<<z))+s for z in range(5)]+[i^1,i^2]
        if s<4:other+=[i+4*k for k in range(1,8)]
        else:other+=[32*A+s%4]
        w0=1.
        for j in other:
            rate=pi[j]/(14*(pi[i]+pi[j]));edges.append((i,j,rate));w0-=rate
        edges.append((i,i,w0))
    i,j,v=zip(*edges,strict=True)
    P=csr_matrix((v,(i,j)),shape=(len(pi),)*2)
    err=diags(pi)@P;bal=norm((err-err.T).data)
    state=np.zeros_like(pi);state[0]=1.
    history=[]
    for t in range(513):
        if t in (0,16,64,128,256,512):history.append([t,float(abs(state-pi).sum()/2)])
        state=P.T@state
    assert history[-1][1]<1.e-9 and bal<1.e-12
    return dict(beta=b,lam=lam,p=p,choices=n,syndromes=len(us),conditioned_columns=n*d,
                min_deletion_ratio=positive,errors=residuals,without_polar=polar_loss,
                lost_auxiliary_coherence=dropping,reencode_error=norm(back-mixed),
                detailed_balance=bal,tv=history)

def filtered():
    rng=np.random.default_rng(76182)
    data=[]
    for i in range(12):
        h=tensor(Z,Z)+.05*tensor(X,I)+rng.uniform(.001,.2)*tensor(Z,Y)
        beta=float(rng.uniform(.4,4.))
        k=beta*h
        w,u=eigh(k)
        dif=w[:,None]-w[None,:]
        tau=expm(-k);tau/=tau.trace()
        for spread in [0.,1.,10.]:
            noise=[];d=0
            for P in (X,Y,Z):
                for F in (tensor(P,I),tensor(I,P)):
                    z=adj(u)@F@u
                    a=spread*rng.normal()
                    x=np.exp(-.5*dif**2-dif/4+1j*dif*a)*z
                    noise.append(u@x@adj(u))
                    d+=u@(.5j*np.tanh(dif/4)*(adj(x)@x))@adj(u)
            err=kms(tau,noise,d)
            wrong=kms(tau,noise,-d)
            assert err<1.e-10
            data.append(dict(beta=beta,spread=spread,error=float(err),wrong_sign=float(wrong)))
    return data
if __name__=='__main__':
    h=history_tests();print(h,flush=True)
    sample=exact_sampler();print(sample,flush=True)
    baths=filtered();print('KMS residual',max(x['error'] for x in baths),flush=True)
    (ROOT/'runs'/'polymer.json').write_text(json.dumps(dict(history=h,thermal=sample,filters=baths),indent=2,allow_nan=False)+'\n')
