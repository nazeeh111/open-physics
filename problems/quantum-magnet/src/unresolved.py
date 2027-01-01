"""Independent channel and entropy calculations for stationary thermal baths.

Direct matrix evolution, operator quadrature with a spectator reference, and
rank-deficient Gram filters. The entropy tests deliberately include an
irreversible cycle and states not commuting with either marginal Hamiltonian.
"""
import json
from pathlib import Path
import numpy as np
from scipy.linalg import expm
from scipy.special import expit
ROOT=Path(__file__).resolve().parents[1]
def adj(a): return a.conj().T
def powm(a,b):
    p,u=np.linalg.eigh(a)
    return (u*p**b)@adj(u)
def vec(a):return a.flatten(order='F')
def lindblad(d,jumps,K):
    g=-1j*K-.5*sum(adj(x)@x for x in jumps)
    eye=np.eye(d)
    return np.kron(eye,g)+np.kron(g.conj(),eye)+sum(np.kron(x.conj(),x) for x in jumps)
def dissipate(X,jumps,K):
    b=sum(adj(x)@x for x in jumps)
    return sum(x@X@adj(x) for x in jumps)-.5*(X@b+b@X)-1j*(K@X-X@K)
def kms(tau,jumps,K):
    d=len(tau);a=powm(tau,.5)
    W=np.kron(a.T,a);L=lindblad(d,jumps,K)
    return max(np.max(abs(L@W-W@adj(L))),np.linalg.norm(L@vec(tau)))
def tilted(tau):
    q,V=np.linalg.eigh(tau)
    d=len(q)
    P=np.roll(np.eye(d),1,axis=0)
    Z=np.diag(np.exp(2j*np.pi*np.arange(d)/d))
    jumps=[powm(tau,.25)@a@powm(tau,-.25) for a in [P,adj(P),Z,adj(Z)]]
    b=adj(V)@sum(adj(x)@x for x in jumps)@V
    s=np.sqrt(q)
    K=V@(-.5j*b*(s[:,None]-s[None,:])/(s[:,None]+s[None,:]))@adj(V)
    assert np.max(abs(adj(K)-K))<2e-13
    return jumps,K
def trial(rng,d,cycle):
    def draw(n):
        a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
        a=a@adj(a)+.25*np.eye(n)
        return a/a.trace()
    tau=draw(d);rho=draw(d*2)
    jumps,K=tilted(tau)
    err=kms(tau,jumps,K)
    if cycle:
        # A directed current with equal stationary flux on each edge.
        p,U=np.linalg.eigh(tau)
        for i in range(d):
            jumps.append(np.outer(U[:,(i+1)%d],U[:,i].conj())*np.sqrt(.1/p[i]))
    nonreversible=kms(tau,jumps,K)
    # Product with identity on an untouched reference.
    I=np.eye(2)
    sigma=np.kron(tau,I/2)
    J=np.array([np.kron(j,I) for j in jumps])
    drift=np.kron(K+.27*tau,I)
    stat=np.linalg.norm(dissipate(sigma,J,drift))
    dr=dissipate(rho,J,drift)
    p,U=np.linalg.eigh(rho);q,V=np.linalg.eigh(sigma)
    overlap=adj(U)@V
    logR=(U*np.log(p))@adj(U)
    logS=(V*np.log(q))@adj(V)
    rate=-np.trace(dr@(logR-logS)).real
    D=np.trace(rho@(logR-logS)).real
    assert rate>0
    # Integrate over log u. The grid and cutoffs are numerical choices.
    lo=np.log(p.min()/q.max())-42
    hi=np.log(p.max()/q.min())+42
    v=np.linspace(lo,hi,560);u=np.exp(v)
    small=p[None,:,None]/(p[None,:,None]+u[:,None,None]*q[None,None,:])
    X=U@(small*overlap)@adj(V)
    Xad=X.swapaxes(-1,-2).conj()
    case=np.trace(Xad@rho,axis1=-2,axis2=-1).real
    f=np.trapezoid(case-1/(1+u),v)
    # Integrate both quadratic forms independently of the spectral derivative.
    def comm(X,j,S):
        c=(j@X-X@j)@powm(S,.5)
        return np.sum(abs(c)**2,axis=(1,2))
    E=np.zeros(len(u))
    for j in J:E+=comm(Xad,j,rho)+u*comm(X,j,sigma)
    production=np.trapezoid(E,v)
    recon=np.trapezoid((X@sigma@Xad)*u[:,None,None],v,axis=0)
    O=np.trapezoid(X*np.sqrt(u[:,None,None]),v,axis=0)/np.pi
    return dict(tilt_kms=float(err),stationary=float(stat),asymmetry=float(nonreversible),
                entropy=float(abs(f-D)),production=float(abs(rate-production)/max(rate,1)),
                reconstruction=float(np.linalg.norm(rho-recon)),
                root=float(np.linalg.norm(O-powm(rho,.5)@powm(sigma,-.5))))
def filters(energies,rate,width):
    labels=np.array(energies,dtype=np.int64)
    d=len(labels);E=labels/rate
    tau=np.diag(np.exp(-E));tau/=np.trace(tau)
    shift=np.roll(np.eye(d),1,axis=0)
    costs=np.roll(labels,-1)-labels
    gaps=np.unique(costs)
    pieces=np.array([shift*(costs==g) for g in gaps])
    w=gaps/rate
    r=np.sqrt(expit(-w))
    if width==0:V=r.reshape(1,-1)
    elif width is None:V=np.diag(r)
    else:
        gram=np.outer(r,r)*np.exp(-.5*width**2*(w[:,None]-w[None,:])**2)
        p,S=np.linalg.eigh(gram)
        assert p.min()>-1e-13
        V=(S*np.sqrt(np.maximum(p,0))).T
    fwd=np.einsum('ad,dij->aij',V,pieces)
    rev=np.einsum('ad,dij->aji',V*np.exp(w/2),pieces)
    v=V.sum(axis=1)
    A=np.einsum('a,aij->ij',v,fwd)
    B=np.einsum('a,aij->ij',v,rev)
    expect=powm(tau,.25)@shift@powm(tau,-.25)
    tilt=np.max(abs(A@powm(B@A,-.5)-expect))
    jumps=[*fwd,*rev]
    K=np.zeros_like(tau)
    err=kms(tau,jumps,K)
    # With one jump per direction, coherences can be transported.
    # On populations this gives the same master equation as full resolution.
    L=lindblad(d,jumps,K)
    pop=np.arange(d)*(d+1)
    plus=np.ones((d,d))/d
    out=(expm(.7*L)@vec(plus)).reshape((d,d),order='F')
    return L[np.ix_(pop,pop)],out,dict(d=d,gaps=len(w),width=width,rank=int(np.linalg.matrix_rank(V)),
                  kms=float(err),tilt=float(tilt))
def main():
    rng=np.random.default_rng(438192)
    rows=[trial(rng,d,k%2) for d in [2,3,4] for k in range(16)]
    worst={key:max(row[key] for row in rows) for key in rows[0]}
    for key,bound in dict(tilt_kms=1e-12,stationary=1e-12,production=1e-12,entropy=1e-12,
                          reconstruction=1e-12,root=5e-8).items():assert worst[key]<bound,(key,worst)
    assert worst['asymmetry']>.01
    scans=[]
    for energies,rate in [([0,1,2,1],2),([0,3,-2,1,1],3),([0,4,8,8,3,5,7],4),
                          ([0,10**9,2*10**9+1,0],10**9),([0,0,0],1)]:
        ref,out,_=filters(energies,rate,None)
        for width in [0,.001,.1,1.,10.,1000.,None]:
            T,R,rec=filters(energies,rate,width)
            rec.update(population_error=float(np.max(abs(ref-T))),
                       state_difference=float(np.linalg.norm(R-out)))
            scans.append(rec)
    m={k:max(x[k] for x in scans) for k in ['tilt','kms','population_error','state_difference']}
    assert max(m['tilt'],m['kms'],m['population_error'])<1e-12 and m['state_difference']>.05
    report=dict(cases=len(rows),cycle_cases=24,maxima=worst,filter_maxima=m,filters=scans)
    print(worst,m)
    (ROOT/'runs'/'unresolved.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
