"""Correlated faults with an environment preserved between visits.

Two physical spins and one fault qubit suffice to test the estimates.
No inference to memory performance is made from the sample amplitudes.
"""
from pathlib import Path
import json
import numpy as np
from scipy.linalg import eigh,expm
from quantum import I,X,Y,Z,tensor
from unresolved import adj,kms,lindblad
ROOT=Path(__file__).resolve().parents[1]
def norm(A):return float(np.linalg.norm(A))
def opnorm(A):return float(np.linalg.norm(A,2))
def tn(A):return float(np.linalg.norm(A,ord='nuc'))
def root(A,p=.5):
    x,u=eigh(A)
    assert x[0]>0
    return (u*x**p)@adj(u)
def gibbs(K):
    t=expm(-K);return t/t.trace()
def bath(K,t):
    v,u=eigh(K);w=v[:,None]-v[None,:];drift=0;jumps=[]
    for P in [X,Y,Z]:
        for Q in [tensor(I,P),tensor(P,I)]:
            z=np.exp(-w*w/4-w/4+1j*t*w)*(adj(u)@Q@u)
            drift+=u@(.5j*np.tanh(w/4)*(adj(z)@z))@adj(u)
            jumps.append(u@z@adj(u))
    return drift,jumps
def lift(Q):
    # tensor order R when present, physical spins, E. The input superoperator
    # uses column vectorization. Leave R and E untouched.
    def act(r):
        d=len(r)//8
        b=r.reshape(d,4,2,d,4,2).transpose(0,2,3,5,4,1)
        y=(b.reshape(-1,16)@Q.T).reshape(d,2,d,2,4,4)
        return y.transpose(0,5,1,2,4,3).reshape(r.shape)
    return act
def reduced(r):return np.einsum('aibi->ab',r.reshape(4,2,4,2))
def trial(rng,beta,w,t):
    def rand(d,e):return rng.normal(size=(d,e))+1j*rng.normal(size=(d,e))
    K=-beta*tensor(Z,Z)/2-.2*tensor(I,Z)
    tau=gibbs(K)
    V=w*(tensor(Y,X)+tensor(X,I)+tensor(I,Y))/3
    new=gibbs(K+V)
    drift,jumps=bath(K+V,t)
    check=kms(new,jumps,drift)
    assert check<1.e-10
    G=lindblad(4,jumps,drift+K+V)
    duration=float(rng.uniform(.2,2.))
    evolve=lift(expm(duration*G));law=lift(G)
    B=lambda A:float(eigh(reduced(A),tau,eigvals_only=True)[-1])
    Bp=lambda A:float(eigh(reduced(A),new,eigvals_only=True)[-1])
    M=rand(8,4)
    ref=np.einsum('iaja->ij',(M@tau@adj(M)).reshape(2,4,2,4))
    M=tensor(root(2*ref,-.5),I,I)@M
    assert abs(norm(M@root(tau))-1)<1.e-10
    full=tensor(M,I)
    def ideal(r):return full@r@adj(full)
    def discrepancy(Y):
        return norm((tensor(I,Y)@M-M@Y)@root(tau))
    def fault(rho,U,site):
        if site==1:Q=tensor(I,U)
        else:Q=tensor(I,U).reshape((2,)*6).transpose(1,0,2,4,3,5).reshape(8,8)
        y=tensor(I,Q)@ideal(rho)@adj(tensor(I,Q))
        base=Q@rho@adj(Q)
        x=ideal(base)
        dsum=sum(discrepancy(tensor(E,I) if site==0 else tensor(I,E)) for E in np.eye(4).reshape(4,2,2))
        a=norm((tensor(I,Q)@full-full@Q)@root(rho))
        assert a<=np.sqrt(B(rho))*dsum+1.e-10
        b=tn(y-x)
        assert b<=a*(2*np.sqrt(B(rho))+a)+1.e-10
        # Pinching domination conditional on the previous fault.
        p=0.
        for F in [I,X,Y,Z]:
            P=tensor(F,I) if site==0 else tensor(I,F)
            p+=opnorm(root(new,-.5)@P@root(new))**2
        assert Bp(base)<=p*Bp(rho)+1.e-9
        return Q,base,b
    rho=tensor(tau,np.diag([.91,.09]))
    physical=ideal(rho)
    Q,rho,a=fault(rho,np.linalg.qr(rand(4,4))[0],0)
    physical=tensor(I,Q)@physical@adj(tensor(I,Q))
    # Check the full differential inequality, including the environment.
    def detect(state):
        z=tn(law(ideal(state))-ideal(law(state)))
        u=2*discrepancy(drift+K+V)
        for J in jumps:
            d=discrepancy(J)
            u+=(2*opnorm(J)+d)*d+discrepancy(adj(J)@J)
        assert z<=B(state)*u+1.e-9
        return z/(B(state)*u),u
    ratio,cost=detect(rho)
    new0=Bp(rho)
    factor=float(eigh(new,tau,eigvals_only=True)[-1])
    mix=evolve(rho)
    assert Bp(mix)<=new0+1.e-10
    sigma=evolve(physical)
    r1=tn(sigma-ideal(mix))
    assert r1<=a+duration*factor*new0*cost+1.e-7
    Q,rho,b=fault(mix,np.linalg.qr(rand(4,4))[0],1)
    sigma=tensor(I,Q)@sigma@adj(tensor(I,Q))
    assert tn(sigma-ideal(rho))<=r1+b+1.e-8
    assert abs(sigma.trace()-1)<1.e-10 and np.linalg.eigvalsh(sigma).min()>-1.e-10
    return dict(beta=beta,w=w,rotation=t,stationary=float(check),duration=duration,
        differential_ratio=ratio,first_fault=a,second_fault=b,
        perturbed_ratio=factor,final_error=tn(sigma-ideal(rho)))
def main():
    rng=np.random.default_rng(500931)
    rows=[trial(rng,b,w,t) for b in [.2,1.4,3.] for w in [0.,.01,.25] for t in [0.,1.,50.,1000.]]
    print(len(rows),max(x['stationary'] for x in rows),max(x['differential_ratio'] for x in rows))
    (ROOT/'runs'/'transfer.json').write_text(json.dumps(rows,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':main()
