"""Small tests of the two-copy criterion. No sampling of bath trajectories.

Lexicographic vector order is R,S,S' (reference, system, column copy).
The activation energies are computed as integers in units of J/2 or J/3.
We use Pauli labels from quantum.py only for the prescribed encoder and readout.
The Gibbs amplitudes are built from exact stabilizer projectors.
"""
from pathlib import Path
from itertools import product
from functools import reduce
import json, math
import numpy as np
from scipy.linalg import eigh, expm, solve_continuous_lyapunov
from scipy.special import expit
from quantum import op, encoded
from tetra import Fe, corrections
ROOT=Path(__file__).resolve().parents[1]
K= np.kron
CUT=1.e-3
I=np.eye(2,dtype=complex)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]],complex)
Z=np.diag([1.,-1.]).astype(complex)
def pauli(s):
    return reduce(K,[{'I':I,'X':X,'Y':Y,'Z':Z}[c] for c in s[::-1]])
def star(A):return A.conj().T
def prod(A):return A@star(A)
def proj(x):return np.outer(x,x.conj())
def norm(x):return float(np.linalg.norm(x))
def herm(x):return (x+star(x))/2
def score(a,b):return float(np.vdot(a,b).real)
def vpart(v,d,m=2):
    return prod(v.reshape(m*d,d))
def partialR(rho,d,m=2):return np.einsum('iaja->ij',rho.reshape(m,d,m,d))
def checkW(W,d,m=2):
    assert np.linalg.eigvalsh(W).min()>-1e-10
    assert norm(np.einsum('iaib->ab',W.reshape(m,d,m,d))-np.eye(d)/m)<1.e-11
def normalcolumns(u):
    e,z=eigh(star(u)@u)
    assert e.min()>1.e-8
    return u@(z/np.sqrt(e))@star(z),float(e.min())
def action(A,jumps):
    out=np.zeros_like(A,dtype=complex)
    for j in jumps:
        b=star(j)@j
        out+=star(j)@A@j-(A@b+b@A)/2
    return out

def benchmark(name,beta):
    # An independent sign decomposition, all energies exact integer labels.
    d=16; Id=np.eye(d)
    words=['ZZII','IZZI','IIZZ','ZIIZ'] if name=='ising' else ['IXXX','XIYY','YYIZ','ZZZI']
    unit=2 if name=='ising' else 3
    assert [sum(w[i]!='I' for w in words) for i in range(4)]==[unit]*4
    checks=[pauli(w) for w in words]
    assert norm(reduce(np.matmul,checks)-Id)==0
    sectors={}
    for signs in product([1,-1],repeat=3):
        h=(*signs,math.prod(signs))
        P=reduce(np.matmul,[(Id+x*D)/2 for x,D in zip(signs,checks)])
        assert norm(P@P-P)==0 and np.trace(P)==2
        sectors[h.count(-1)]=sectors.get(h.count(-1),0)+P
    assert set(sectors)=={0,2,4} and norm(sum(sectors.values())-Id)==0
    root=sum(math.exp(-beta*h/(2*unit))*P for h,P in sectors.items())
    root/=norm(root)
    jump=[];B=np.zeros((d*d,d*d),complex)
    for i,c in product(range(4),'XYZ'):
        A=pauli('I'*i+c+'I'*(3-i))
        parts={}
        for h,P in sectors.items():
            for g,Q in sectors.items():parts[h-g]=parts.get(h-g,0)+P@A@Q
        assert norm(sum(parts.values())-A)==0
        for h,L in parts.items():
            if not norm(L):continue
            j=math.sqrt(expit(-beta*h/unit))*L
            weighted=math.sqrt(expit(beta*h/unit))*L
            assert norm(j@root-root@weighted)<1.e-12
            D=K(j,Id)-K(Id,weighted.T)
            B+=star(D)@D/2
            jump.append(j)
    # Independent applications to non-Hermitian test matrices.
    rng=np.random.default_rng(17991)
    residual=norm(B@root.ravel())
    for _ in range(6):
        A=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        residual=max(residual,norm(B@(A@root).ravel()+(action(A,jump)@root).ravel()))
    assert residual<2.e-12
    e,z=eigh(B,driver='evd')
    assert abs(e[0])<5.e-13 and e[1]>1.e-10
    ed=z[:,e<=CUT]
    rank=ed.shape[1]
    psi=encoded('tetra') if name=='tetra' else np.eye(32)[[0,-1]].sum(axis=0)/math.sqrt(2)
    if name=='tetra':
        W=sum(proj(K(I,op(p,4))@psi) for p in corrections)
    else:
        # Deterministic ties sent to the zero logical outcome.
        areas=np.array([j.bit_count()<=2 for j in range(16)])
        W=np.diag(np.r_[areas,~areas]/2)
        idx=np.arange(16)*17
        comp=np.delete(B,idx,axis=0)
        assert norm(comp[:,idx])<1.e-10
        assert np.linalg.eigvalsh(np.delete(comp,idx,axis=1))[0]>=1-1.e-10
        assert norm(np.delete(ed,idx,axis=0))<1.e-9
    checkW(W,d)
    qref=psi.reshape(2,d)*math.sqrt(2)
    assert norm(sectors[0]@qref.T-qref.T)<1.e-12
    raw=np.stack([K(v,qref[0].conj()) for v in qref],axis=1)
    cost=score(raw,B@raw)
    if name=='tetra':assert abs(cost-24*expit(-2*beta/3))<1.e-11
    trial=raw if name=='tetra' else np.stack([K(v,v.conj()) for v in qref],axis=1)
    t=40.
    # Adjoint physical evolution of a decoder effect by a direct exponential.
    # This test is independent of the doubled parent and its eigensystem.
    G=np.zeros_like(B)
    for j in jump:
        E=star(j)@j
        G+=K(star(j),j.T)-(K(E,Id)+K(Id,E.T))/2
    Tw=expm(t*G)
    effect=np.block([[(Tw@W[i*d:(i+1)*d,j*d:(j+1)*d].ravel()).reshape(d,d)
                       for j in range(2)] for i in range(2)])
    checkW(effect,d)
    f=score(effect,proj(psi))
    if name=='tetra':assert abs(f-Fe(beta,t))<1.e-10
    result=dict(model=name,betaJ=beta,jumps=len(jump),spectrum=e[:10].tolist(),
                gap=float(e[1]),rank=rank,residual=residual,ground_Bell_cost=cost,
                input_readout_at_40=f)
    if rank>=2:
        v,g=normalcolumns(ed@(star(ed)@trial))
        energies=np.einsum('ij,ij->j',v.conj(),B@v).real
        w=v.T.ravel()/math.sqrt(2)
        rho=vpart(w,d)
        assert norm(partialR(rho,d)-I/2)<1.e-10
        witness=score(W,rho)
        if name=='ising':assert witness<=.5+1.e-11
        evolved=score(effect,rho)
        overlap=float(np.sum(np.exp(-t*e)[:,None]*abs(star(z)@v)**2).real/2)
        bound=witness-math.sqrt(max(0.,1-overlap**2))
        linear=witness-math.sqrt(-math.expm1(-2*CUT*t))
        assert evolved>=bound-1.e-11 and bound>=linear-1.e-11
        result.update(smallest_gram=g,erasure_witness=witness,projected_at_40=evolved,
                      individual_costs=(2*energies).tolist(),bound_at_40=bound,band_bound_at_40=linear)
    else:
        assert rank==1
        result.update(erasure_witness=.25)
    print(name,beta,rank,result['gap'],result['erasure_witness'],f,flush=True)
    return result

def mixed_tests():
    """KMS-reversible channels with GNS nonnormality and stationary drifts.
    Test the small-loss lift with independent quadrature and full Choi states.
    """
    rng=np.random.default_rng(417021)
    def rand(d,n):return rng.normal(size=(d,n))+1j*rng.normal(size=(d,n))
    d=3;m=2
    tnodes,weights=np.polynomial.legendre.leggauss(112)
    tnodes=.5*(tnodes+1);weights*=.5
    rows=[]
    for i in range(24):
        p=np.array([.62,.27,.11])
        tau=np.diag(p);sig=K(np.eye(m)/m,tau)
        root=np.sqrt(tau)
        U=np.linalg.qr(rand(d,d))[0]
        # Measure in U, prepare a Gibbs-weighted ray.
        jumps=[]
        for b in U.T:
            a=root@b
            jumps.append(np.outer(a,b.conj())/norm(a))
        H=np.diag([.1,-.7,.8])*(i%2)
        R=np.diag(np.sqrt(np.tile(p,d)))
        Rinv=np.diag(1/np.diag(R))
        G0=sum(K(star(j),j.T) for j in jumps)-np.eye(d*d)
        G0+=1j*(K(H,np.eye(d))-K(np.eye(d),H.T))
        G=R@G0@Rinv
        KMS=np.diag(np.sqrt(np.repeat(p,d)*np.tile(p,d)))
        if i%2==0:assert norm(KMS@G0-star(G0)@KMS)<1.e-11
        else:assert norm(KMS@G0-star(G0)@KMS)>.1
        assert norm(G@root.ravel())<1.e-11 and norm(star(G)@root.ravel())<1.e-11
        B=-herm(G);A=(G-star(G))/(2j)
        p0=prod(G);p1=prod(star(G))
        nonnormal=norm(p0-p1)
        assert nonnormal>1.e-6
        assert np.linalg.eigvalsh(B)[0]>-1.e-11
        # Compare direct rotation average with the static resolvent.
        h,V=eigh(A);cutoff=.86
        freqs=h[:,None]-h[None,:]
        C=V@((star(V)@B@V)/(1+(freqs/cutoff)**2))@star(V)
        bracket=A@C-C@A
        assert norm(A@bracket-bracket@A+cutoff**2*(C-B))<1.e-10
        assert np.linalg.eigvalsh(C)[0]>-1.e-11
        # Analytic integral on each interval [0,45/a], with a numerical quadrature check.
        acc=np.zeros_like(C)
        for t,w in zip(tnodes*45/cutoff,weights*45/2,strict=True):
            u=(V*np.exp(1j*h*t))@star(V)
            acc+=w*np.exp(-cutoff*t)*(star(u)@B@u+u@B@star(u))
        average_err=norm(acc-C)
        assert average_err<1.e-10,average_err
        # A separate static test by one discounted Lyapunov equation.
        R0=star(G)-cutoff/2*np.eye(d*d)
        A0=solve_continuous_lyapunov(R0,-2*B)
        equation=norm(cutoff*A0-star(G)@A0-A0@G-2*B)
        assert equation<1.e-10 and norm(A0-star(A0))<1.e-10
        direct=np.zeros_like(A0)
        for u,w in zip(tnodes*45/cutoff,weights*45,strict=True):
            propagator=expm(G*u)
            direct+=w*np.exp(-cutoff*u)*(np.eye(d*d)-star(propagator)@propagator)
        lyr=norm(direct-A0)
        assert lyr<2.e-10,lyr
        Ta=expm(G/cutoff)
        assert np.linalg.eigvalsh(A0-(np.eye(d*d)-star(Ta)@Ta)/math.e).min()>-1.e-10
        # Tracing out the physical system yields an exactly mixed reference.
        X=rand(m*d,m*d)
        rho=prod(X)+1.4*np.eye(m*d)
        dr,U=eigh(partialR(rho,d,m))
        normR=(U/np.sqrt(m*dr))@star(U)
        rho=K(normR,np.eye(d))@rho@K(normR,np.eye(d))
        s=float(rng.uniform(.02,1.4))
        T=expm(s*G)
        channel=star(expm(s*G0))
        def move(x):
            return np.block([[(channel@x[a*d:(a+1)*d,b*d:(b+1)*d].ravel()).reshape(d,d)
                              for b in range(m)] for a in range(m)])
        assert norm(move(sig)-sig)<1.e-11
        out=move(rho)
        end=move(out)
        def ent(x):
            ex=np.linalg.eigvalsh(x)
            return float(ex@np.log(ex)-(np.diag(x).real@np.log(sig.diagonal())))
        drop=ent(rho)-ent(end)
        q=sig.diagonal()
        er,base=eigh(end)
        state=np.zeros((m*d*d,)*2,complex)
        for u,w in zip(tnodes,weights,strict=True):
            Y=base@((star(base)*np.sqrt(q))*(er[:,None]/((1-u)*er[:,None]+u*q)))
            cols=Y.reshape(m,d,m,d).transpose(0,1,3,2).reshape(m*d*d,m)
            state+=w*prod(cols)
        def discard(z):return np.einsum('iaja->ij',z.reshape(m*d,d,m*d,d))
        lift_error=norm(discard(state)-end)
        assert lift_error<1.e-10,lift_error
        step=K(I,T);two=step@step
        loss=1-score(star(two)@two,state)
        assert 0<loss<=drop+1.e-12
        center=step@state@star(step)
        delta=1-score(star(two)@two,state)
        bound=(cutoff/2+np.linalg.norm(B,2)**2/cutoff)*delta+np.linalg.norm(B,2)*math.exp(-s*cutoff)
        midpoint=score(K(I,C),center)
        assert midpoint<=bound+1.e-12
        # Independent positivity regression for the system-plus-reference Schur complement.
        rem=move(discard(state))-discard(star(step)@state@step)
        assert np.linalg.eigvalsh(rem)[0]>-1.e-11
        # Modulate an arbitrary amplitude and compare its true contracted trajectory.
        v=rand(d*d,1).ravel()
        v/=norm(v)
        x=expm(G/cutoff)@v
        u=expm(1j*A/cutoff)@v
        z=1-score(u,x)
        integral=sum((w/cutoff)*score(B,proj(expm(1j*A*t/cutoff)@v))
                     for w,t in zip(weights,tnodes,strict=True))
        assert z<=integral+1.e-10 and integral<=2*math.e*score(C,proj(v))/cutoff+1.e-11
        rows.append(dict(drift=bool(i%2),s=s,nonnormal=nonnormal,entropy_drop=drop,
                         contraction_loss=loss,lift_error=lift_error,rotation_error=average_err,
                         lyapunov_error=lyr,equation_error=equation,
                         min_remainder=float(np.linalg.eigvalsh(rem)[0]),midpoint=midpoint,
                         rotation_loss=z,integral=float(integral)))
    return rows

def rotating_examples():
    # A freely precessing qubit. The static singular band sees only its diagonal.
    # Add dephasing along X. It is then essential to test the rotation of this axis.
    H=Z/2
    A=K(H,I)-K(I,H.T)
    h,V=eigh(A)
    a=.01
    examples=[]
    for rate in [0.,1.e-5,.05,.5]:
        B=rate*(np.eye(4)-K(X,X))
        G=1j*A-B
        C=V@((star(V)@B@V)/(1+((h[:,None]-h[None,:])/a)**2))@star(V)
        direct=np.linalg.eigvalsh(C)
        pred=np.sort(rate*np.array([0.,2.,1-1/(1+(2/a)**2),1+1/(1+(2/a)**2)]))
        assert norm(direct-pred)<1.e-10
        pure=int(np.sum(np.linalg.svd(G,compute_uv=False)<=a))
        band=int(np.sum(direct<=a*a))
        t=1/a
        # Decoder inverts the known physical precession.
        S=expm(-1j*A*t)@expm(G*t)
        f=float(np.trace(S).real/4)
        if rate==0: assert abs(f-1)<1.e-10 and pure==2 and band==4
        if rate>=.05: assert band==1 and f<.26
        examples.append(dict(rate=rate,cutoff=a,t=t,generator_rank=pure,
                             rotation_spectrum=direct.tolist(),rotating_rank=band,Fe=f))
    return examples

def main():
    rows=[benchmark(name,b) for b in (4,8,10,12,14,16,18,20) for name in ['ising','tetra']]
    tests=mixed_tests()
    examples=rotating_examples()
    obj=dict(cutoff=CUT,matched=rows,kms_and_drift=tests,rotations=examples)
    print('maximum lift error',max(x['lift_error'] for x in tests))
    print('maximum rotation error',max(x['rotation_error'] for x in tests))
    print('maximum fraction of entropy drop',max(x['contraction_loss']/x['entropy_drop'] for x in tests))
    print(examples,flush=True)
    (ROOT/'runs'/'criterion.json').write_text(json.dumps(obj,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':main()
