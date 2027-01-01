"""Direct density-matrix checks and a finite-resolution experiment.
The basis is reference first, then memory bits 1 through n in little-endian order.
"""
import json
import math
from itertools import product
from functools import reduce
import numpy as np
from scipy.sparse import csr_matrix,identity,kron
from scipy.sparse.linalg import expm_multiply
from scipy.linalg import expm,eigh
from scipy.special import expit
from compact import Compact,ROOT
I=np.eye(2,dtype=complex)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]],complex)
Z=np.diag([1.,-1.]).astype(complex)

def tensor(*args):
    return reduce(np.kron,args)
def op(p,n):
    return tensor(*[(I,X,Z,Y)[((p>>i)&1)+2*((p>>(n+i))&1)] for i in reversed(range(n))])
def vec(A):
    return A.reshape(-1,order='F')
def liouvillian(H,jumps):
    d=len(H);ident=identity(d,dtype=complex,format='csr')
    N=csr_matrix(-1j*H)
    out=csr_matrix((d*d,d*d),dtype=complex)
    for A in jumps:
        L=csr_matrix(A)
        out+=kron(L.conjugate(),L,format='csr')
        N=N-0.5*(L.conj().T@L)
    return out+kron(ident,N,format='csr')+kron(N.conjugate(),ident,format='csr')
def projector(u):
    return np.outer(u,u.conj())

def spectrum(H,detectors,w,beta):
    # Project onto the exact two stabilizer signs, then group *equal* gaps,
    # including degeneracies of excited-state transitions.
    sectors=[]
    for signs in product([1,-1],repeat=len(detectors)-1):
        if len(detectors)==4:
            U=reduce(np.matmul,[(np.eye(16)+s*t)/2 for s,t in zip(signs,detectors[:-1])])
            e=sum(a*(1-s)/2 for a,s in zip(w,(*signs,math.prod(signs))))
            assert np.linalg.norm(H@U-e*U)<1e-13
            sectors.append((e,U))
            continue
        x,z=signs
        U=(np.eye(16)+x*detectors[0])@(np.eye(16)+z*detectors[1])/4
        e=sum(a*(1-s)/2 for a,s in zip(w,(x,z,x*z)))
        assert np.linalg.norm(H@U-e*U)<1e-13
        sectors.append((e,U))
    jumps=[]
    for i in range(4):
        for local in (X,Y,Z):
            P=tensor(*[local if j==i else I for j in reversed(range(4))])
            parts={}
            for ef,f in sectors:
                for ei,b in sectors:
                    de=round(ef-ei,12)
                    parts[de]=parts.get(de,0)+f@P@b
            for de,L in parts.items():
                if np.linalg.norm(L)>1e-12:jumps.append(math.sqrt(expit(-beta*de))*L)
    return jumps
def cnot(psi,a,b):
    # Number memory bits from zero.
    v=np.zeros_like(psi)
    for i in range(len(psi)):
        v[i^(((i>>a)&1)<<b)]=psi[i]
    return v
def encoded(name):
    if name.startswith('tetra'):
        v=np.zeros(32,dtype=complex)
        for b,u,h in product([0,1],repeat=3):
            v[16*b+8*b+u+2*h]=(-1)**(u*(b+1))/math.sqrt(8)  # |->|+> and controlled Z
        for a,d in [(0,2),(1,2),(2,3)]:v=cnot(v,a,d)
        return v
    v=np.zeros(32,dtype=complex)
    for b,h in product([0,1],repeat=2):v[16*b+b+2*h]=.5
    for a,b in [(1,0),(0,2),(1,3)]:v=cnot(v,a,b)
    assert np.count_nonzero(v)==4 and np.all(v[[0,15,16+5,16+10]]==.5)
    return v

def bellbasis(model):
    init=encoded(model.name)
    words=np.zeros((32,32),complex)
    reps={}
    # Independent observables on the input Bell state, reference included.
    labels=[np.kron(Z,op(3<<4,4)),np.kron(X,op(5,4))]
    labels.extend(np.kron(I,D) for D in (tensor(X,X,X,X),tensor(Z,Z,Z,Z),tensor(I,Z,I,Z)))
    if model.name.startswith('tetra'):
        labels=[tensor(Z,Z,Z,I,I),tensor(X,X,I,I,Z)]
        # Test measured check bits in their *echelon* order. The three independent
        # syndrome signs are calibrated relative to the encoded Bell state.
        for s0 in model.s:
            D0=tensor(I,op(s0,4))
            labels.append(float(np.vdot(init,D0@init).real)*D0)
    assert all(np.linalg.norm(A@init-init)<1e-14 for A in labels)
    for i in range(256):
        v=tensor(I,op(i,4))@init
        bits=sum(1<<j for j,A in enumerate(labels) if np.vdot(v,A@v).real<0)
        assert bits==model.label(i)
        if bits not in reps:words[:,bits]=v;reps[bits]=i
    assert np.linalg.norm(words.conj().T@words-np.eye(32))<1e-12
    return words,reps

def run_four():
    rows=[]
    b=16.
    for name in ('balanced','pair','weakened','tetra','tetra_weak'):
        model=Compact(name)
        D=[tensor(A,A,A,A) for A in (X,Z,Y)]
        if name.startswith('tetra'):
            D=[tensor(X,X,X,I),tensor(Y,Y,I,X),tensor(Z,I,Y,Y),tensor(I,Z,Z,Z)]
            assert np.array_equal(reduce(np.matmul,D),np.eye(16))
            assert all(np.linalg.norm(tensor(I,A)@encoded(name)-encoded(name))<1e-13 for A in D)
        H=sum(u*(np.eye(16)-a)/2 for u,a in zip(model.w,D))
        jumps=spectrum(H,D,model.w,b)
        L=liouvillian(H,jumps)
        eq=expm(-b*H);eq/=np.trace(eq)
        assert np.linalg.norm(L@vec(eq))<1e-12
        psi=encoded(name);init=projector(psi)
        rho=np.column_stack([vec(init[i:i+16,j:j+16]) for i in (0,16) for j in (0,16)])
        B,reps=bellbasis(model)
        target=model.solve(b,[40])[0]
        table=np.argmax(target.reshape(-1,4),axis=1)
        correct=np.arange(8)*4+table
        result=dict(name=name,independent_residual=0.,table=[hex(reps[int(j)]) for j in correct],stress=[])
        # Static coherent offsets on a fixed dissipator, with a norm budget v.
        rng=np.random.default_rng(45162)
        V=np.zeros_like(H)
        for i in range(4):
            a=rng.normal(size=3);a/=np.linalg.norm(a)
            V+=sum(u*op(v<<i,4) for u,v in zip(a,[1,17,16]))/4
        assert abs(np.max(abs(np.linalg.eigvalsh(V)))-1)<1e-12
        for v in [0.,.001,.005,.01,.02] if name in ('balanced','tetra') else [0.]:
            Lv=L+liouvillian(v*V,[])
            out=expm_multiply(40*Lv,rho)
            s=np.block([[out[:,2*i+j].reshape(16,16,order='F') for j in range(2)] for i in range(2)])
            assert abs(np.trace(s)-1)<1e-10 and np.linalg.eigvalsh(s).min()>-1e-10
            assert np.linalg.norm(np.trace(s.reshape(2,16,2,16),axis1=1,axis2=3)-I/2)<1e-10
            ch=B.conj().T@s@B
            if v==0:
                result['independent_residual']=float(np.max(abs(ch-np.diag(target))))
                assert result['independent_residual']<1e-9
            # Project onto each measured syndrome and undo the frozen representative.
            recovered=0.
            for k,j in enumerate(correct):
                block=B[:,4*k:4*(k+1)]
                p=block@block.conj().T
                u=tensor(I,op(reps[int(j)],4))
                recovered+=float(np.vdot(psi,u@p@s@p@u.conj().T@psi).real)
            assert abs(recovered-ch.diagonal()[correct].sum().real)<1e-10
            result['stress'].append(dict(offset=v,Fe=recovered,stationarity_residual=float(np.linalg.norm(Lv@vec(eq)))))
        rows.append(result)
    return rows

def spectator():
    # Here the order is R,A,B in the usual tensor order.
    psi=np.array([1,0,0,0,0,0,1,0],complex)/np.sqrt(2)
    parity=tensor(I,Z,Z); flip=tensor(I,I,X)
    rows=[];res=0
    for eta in [1e-6,1e-4,.001,.01,.1,.2]:
        H=eta*parity
        beta=1.
        p=expit(2*beta*eta)
        a=math.sqrt(p)*flip@(np.eye(8)+parity)/2
        b=math.sqrt(1-p)*flip@(np.eye(8)-parity)/2
        for overlap in (0.,.5,1.,math.exp(-.5*(4*eta*30)**2)):
            L=liouvillian(H,[math.sqrt(1+overlap)*(a+b)/math.sqrt(2),
                              math.sqrt(1-overlap)*(a-b)/math.sqrt(2)])
            gibbs=expm(-beta*H);gibbs/=np.trace(gibbs)
            assert np.linalg.norm(L@vec(gibbs))<1e-12
            for t in [0.,.5,2.,10.]:
                rho=expm_multiply(t*L,vec(projector(psi))).reshape(8,8,order='F')
                k=overlap*math.sqrt(p*(1-p))
                c=expm(t*np.array([[-.5-2j*eta,k],[k,-.5+2j*eta]]))[:,0]
                err=np.max(abs(c-2*np.array([rho[0,6],rho[1,7]])))
                res=max(res,float(err))
                F=.5*(1+sum(abs(c)))
                pt=rho.reshape(2,4,2,4).transpose(2,1,0,3).reshape(8,8)
                assert abs(F-.5*np.linalg.norm(pt,ord='nuc'))<1e-11
                rows.append(dict(eta=eta,overlap=overlap,t=t,Fe=float(F)))
    assert res<1e-10
    return rows,res

def entropy_and_witness():
    rng=np.random.default_rng(3327)
    def rand(d):return rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    def density(d):
        a=rand(d);a=a@a.conj().T+.1*np.eye(d)
        return a/np.trace(a)
    def apply(A,f):
        v,u=eigh(A)
        return (u*f(v))@u.conj().T
    def hs(a):return np.linalg.norm(a)**2
    def tn(a):return np.linalg.norm(a,ord='nuc')
    worst=0;ratio=0;min_ratio=1e10
    for trial in range(100):
        dim=4;ref=3;d=dim*ref;iden=np.eye(ref)
        A=rand(dim);u,_=np.linalg.qr(A);e=np.array([0,1,1,2])
        omega=trial%5-2
        X=u@(rand(dim)*((e[None,:]-e[:,None])==omega))@u.conj().T
        beta=.7; r=math.exp(-beta*omega)
        H=(u*e)@u.conj().T
        tau=expm(-beta*H);tau/=np.trace(tau)
        sig=tensor(tau,iden/ref)
        rho=density(d);R=apply(rho,np.sqrt);S=apply(sig,np.sqrt);O=R@np.linalg.inv(S)
        X=tensor(X,iden)
        def jump(A,x):
            C=A.conj().T@A
            return A@x@A.conj().T-(C@x+x@C)/2
        dr=jump(X,rho)+r*jump(X.conj().T,rho)
        ent=-np.trace(dr@(apply(rho,np.log)-apply(sig,np.log))).real
        v,u=eigh(rho);y=u.conj().T@X@u
        direct=np.sum(abs(y)**2*(v[None,:]-r*v[:,None])*(np.log(v)[None,:]-np.log(r*v[:,None])))
        lower=4*hs((X@O-O@X)@S)
        worst=max(worst,abs(ent-direct)/max(1,ent))
        assert ent>=lower-1e-8
        if lower>1e-10:min_ratio=min(min_ratio,float(ent/lower))
        # Noncommuting Gibbs witness on two degenerate classical blocks.
        rec=np.zeros_like(rho);B=np.zeros_like(rho)
        T=apply(tau,np.sqrt)
        for mask in [[1,1,0,0],[0,0,1,1]]:
            P=np.diag(mask);wt=np.trace(P@tau).real
            def part(a):return np.einsum('i,iaib->ab',np.array(mask),a.reshape(dim,ref,dim,ref))
            rec+=tensor(T@P@T/wt,part(rho))
            B+=tensor(P,part(O@sig)*ref/wt)
        delta=np.linalg.norm(R-B@S)
        assert abs(np.trace(rec)-1)<1e-11
        ratio=max(ratio,tn(rec-rho)/delta)
    assert worst<1e-10 and ratio<=4*(1+math.sqrt(2))
    return dict(trials=100,max_relative_entropy_error=worst,min_lower_ratio=min_ratio,max_witness_ratio=ratio)

def regression():
    # Reverse orientations count twice. The earlier prefactor 1/2 fails.
    E=np.array([0,.5,1,.5]);beta=math.log(3)
    P=tensor(X,I);O=np.zeros((4,4));O[0,1]=1;O[2,3]=-.5
    weights=np.exp(-beta*E); delta=E[:,None]-E[None,:]
    def q(A):return float((abs(A)**2*weights).sum()/weights[1])
    lhs=sum(expit(-d)*q(F@O-O@F) for d,F in [(u*beta,P*(delta==u)) for u in (-1,0,1)])
    rhs=float((abs(P@O-O@P)**2*weights*expit(-beta*(E[[2,3,0,1]]-E))).sum()/weights[1])
    assert abs(lhs-17/16)<1e-12 and abs(rhs/2-18/16)<1e-12 and lhs>rhs/4
    return dict(lhs=lhs,old=rhs/2,corrected=rhs/4)
def main():
    # SciPy may sample random signs when estimating norms for expm_multiply.
    # Seed NumPy's legacy stream as well as the explicit physical generators.
    np.random.seed(823711)
    rows=run_four()
    spec,err=spectator()
    x=dict(thermal=rows,spectator=spec,max_coherence_err=err,entropy=entropy_and_witness(),counterexample=regression())
    print(rows,err,x['entropy'],x['counterexample'])
    (ROOT/'runs'/'quantum.json').write_text(json.dumps(x,indent=2)+'\n')
if __name__=='__main__':main()
