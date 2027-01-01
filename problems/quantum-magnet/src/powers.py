"""Numerical attacks on the dimension-independent qubit estimates.

The tests use full matrix dilations. The pure-state roof can be evaluated
analytically for the symmetric example and by Wootters' formula for the
physical qubit channels. Other dimensions test the intermediate inequalities.
"""
import math,json
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
ROOT=Path(__file__).resolve().parents[1]
I=np.eye(2,dtype=complex)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]],complex)
Z=np.diag([1.,-1.]).astype(complex)
def adj(A):return A.conj().T
def prod(A):return A@adj(A)
def norm(A):return float(np.linalg.norm(A))
def real(A):return float(A.real)
def root(A):
    v,w=eigh((A+adj(A))/2)
    assert v.min()>-1.e-11
    return (w*np.sqrt(np.maximum(v,0.)))@adj(w)
def partial(A,d):return np.einsum('aiaj->ij',A.reshape(2,d,2,d))
def metric(A,D):
    p,U=eigh(D)
    assert p.min()>1.e-12
    B=adj(U)@A@U
    V=U@(2*B/(p[:,None]+p[None,:]))@adj(U)
    assert norm(D@V+V@D-2*A)<1.e-9
    return real(np.trace(A@V)),V
def rand(rng,n,d):return rng.standard_normal((n,d))+1j*rng.standard_normal((n,d))
def concur(rho):
    # Wootters' formula via singular values of the spin-flip bilinear form.
    p,U=eigh((rho+adj(rho))/2)
    F=U*np.sqrt(np.maximum(p,0.))
    s=np.linalg.svd(F.T@np.kron(Y,Y)@F,compute_uv=False)
    return float(max(0.,2*s[0]-sum(s)))
def channel(rho,U):
    return np.einsum('bei,aicj,dej->abcd',U,rho.reshape(2,2,2,2),U.conj()).reshape(4,4)
def qubits(rng):
    # Fixed qubit input and output. The concurrence supremum is unchanged
    # by a qubit input unitary since it moves to the reference.
    phi=np.eye(2).ravel()/math.sqrt(2)
    two=np.outer(phi,phi)
    maxfilter=maxinc=0.
    n=0;tested=0
    for noise in (.0001,.003,.02,.1,.32,.75,1.):
        for trial in range(32):
            D=rand(rng,6,2)
            U=np.linalg.qr(D)[0].reshape(2,3,2)
            U=np.concatenate([math.sqrt(1-noise)*I[:,None,:],math.sqrt(noise)*U],axis=1)
            C=channel(two,U);kappa=concur(C)
            v=rand(rng,4,1).ravel();v/=norm(v)
            initial=np.outer(v,v.conj())
            final=channel(initial,U)
            err=abs(concur(final)-2*abs(np.linalg.det(v.reshape(2,2)))*kappa)
            maxfilter=max(maxfilter,err)
            assert err<5.e-8,err
            n+=1
            r=two
            for k in range(1,26):
                r=channel(r,U)
                ck=concur(r)
                lower=2*real(np.vdot(r,two))-1
                maxinc=max(maxinc,ck-kappa**k,lower-ck)
                assert ck<=kappa**k+1.e-7 and lower<=ck+1.e-7
                tested+=1
    return dict(filter_trials=n,max_abs_filter_error=maxfilter,powers=tested,
                max_inequality_excess=maxinc)

def test_dilation(rng,V):
    # V[r,e,b] is a purification, with reference r, bath e and receiver b.
    m,e,b=V.shape
    assert m==2
    W=V.reshape(2*e,b)
    omega=prod(W)
    assert norm(np.einsum('aibi->ab',omega.reshape(2,e,2,e))-I/2)<1.e-11
    rho=partial(omega,e)
    sig=np.kron(I/2,rho)
    Bs=[partial(np.kron(P,np.eye(e))@omega,e) for P in (X,Y,Z)]
    g,_=metric(omega-sig,sig)
    gm=[];gap=0.;cmax=1.
    for j,B in enumerate(Bs):
        gj,H=metric(B,rho)
        L=eigh(H)[1]
        p=np.diag(adj(L)@rho@L).real
        r=np.array([np.diag(adj(L)@B1@L).real/p for B1 in Bs])
        assert np.max(np.sum(r*r,axis=0))<=1+1.e-10
        c=float(p@np.sqrt(np.maximum(0.,1-np.sum(r*r,axis=0))))
        cmax=min(cmax,c)
        gap=max(gap,abs(float(p@(r[j]*r[j]))-gj),gj+c*c-1)
        gm.append(gj)
    gap=max(gap,abs(sum(gm)-g))
    assert gap<1.e-9
    assert g<=3*(1-cmax*cmax)+1.e-9
    # Uhlmann by explicit Stinespring recovery into a qubit and an ancillary copy.
    size=max(e,(b+1)//2)
    # Pad the ancillary index of the two Bell components separately.
    target=np.kron(I/math.sqrt(2),np.pad(root(rho),((0,0),(0,size-e))))
    left,sing,right=np.linalg.svd(adj(target)@W,full_matrices=False)
    dec=left.conj()@right.conj()
    assert norm(adj(dec)@dec-np.eye(b))<1.e-10
    recovered=(W@dec.T).reshape(2,e,2,size)
    Fe=norm((recovered[0,:,0]+recovered[1,:,1])/math.sqrt(2))**2
    affinity=np.vdot(target,W@dec.T)
    assert abs(sum(sing)-affinity)<1.e-10
    f=real(abs(affinity)**2)
    assert Fe+1.e-9>=f and f>=1/(1+g)-1.e-9,(Fe,f,g)
    return dict(bath=e,receiver=b,g=g,sector_terms=gm,max_steering_residual=gap,
                upper_c_from_steering=cmax,product_F=f,explicit_Fe=Fe)

def main():
    rng=np.random.default_rng(980117)
    # Purify the symmetric projector on R,E in the three-dimensional receiver.
    V=np.zeros((2,2,3),complex)
    V[0,0,0]=V[1,1,2]=1/math.sqrt(3)
    V[0,1,1]=V[1,0,1]=1/math.sqrt(6)
    sat=test_dilation(rng,V)
    assert abs(sat['g']-1/3)<1.e-12
    assert abs(sat['upper_c_from_steering']**2-8/9)<1.e-12
    assert abs(sat['explicit_Fe']-.75)<1.e-12
    max_symmetric_error=0.
    for _ in range(512):
        v=rand(rng,2,1).ravel();v/=norm(v)
        x=np.einsum('aeb,e->ab',V,v.conj());x/=norm(x)
        max_symmetric_error=max(max_symmetric_error,abs(real(4*np.linalg.det(prod(x)))-8/9))
    assert max_symmetric_error<1.e-12
    rows=[]
    for d,b in [(2,2),(2,3),(3,4),(4,3),(5,7),(8,5),(9,17),(18,10)]:
        for i in range(16):
            V=np.linalg.qr(rand(rng,d*b,2))[0].T.reshape(2,d,b)/math.sqrt(2)
            rows.append(test_dilation(rng,V))
    result=dict(symmetric=sat,ray_count=512,max_symmetric_error=max_symmetric_error,
                qubits=qubits(rng),dilations=rows)
    print(sat,result['qubits'],len(rows),max(x['max_steering_residual'] for x in rows),flush=True)
    (ROOT/'runs'/'powers.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':main()
