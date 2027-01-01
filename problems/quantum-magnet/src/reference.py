"""Regression for the full-reference Gibbs mixture in the channel proof."""
import json
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
def adj(a):return a.conj().T
def trace_norm(a):return float(np.linalg.svd(a,compute_uv=False).sum())
def sample(rng,d):
    a=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    h=a@adj(a)+.2*np.eye(d)
    return h/h.trace()
def check(d,seed,stationary):
    rng=np.random.default_rng(seed)
    components=[sample(rng,d) for _ in range(3)]
    weight=rng.dirichlet(np.ones(3))
    tau=sum(p*x for p,x in zip(weight,components))
    sigma=np.kron(tau,np.eye(d)/d)
    mix=[np.kron(x,np.eye(d)/d) for x in components]
    assert trace_norm(sigma-sum(p*s for p,s in zip(weight,mix)))<3e-15
    rho=sigma if stationary else sample(rng,d*d)
    a,u=np.linalg.eigh(rho);b,v=np.linalg.eigh(sigma)
    M=adj(u)@v
    # Integrate the Sylvester solution with a reference as large as the system.
    x=np.linspace(-48,48,401);w=np.exp(x)
    X=u@(a[None,:,None]/(a[None,:,None]+w[:,None,None]*b[None,None,:])*M)@adj(v)
    elements=[];old=[]
    for s in mix:
        value=X@s@X.conj().swapaxes(-1,-2)
        elements.append(np.trapezoid(w[:,None,None]*value,x,axis=0))
        old.append(np.trapezoid(w[:,None,None]*(d/2)*value,x,axis=0))
    new=sum(p*y for p,y in zip(weight,elements));wrong=sum(p*y for p,y in zip(weight,old))
    assert abs(new.trace()-1)<2e-13 and trace_norm(new-rho)<5e-13
    assert abs(wrong.trace()-d/2)<2.e-13
    if d>2:assert trace_norm(wrong-rho)>.49
    if stationary:
        assert np.max(abs(X-np.eye(d*d)/(1+w[:,None,None])))<2e-12
        assert all(trace_norm(s-v)<2e-12 for s,v in zip(mix,elements))
    return dict(reference=d,stationary=stationary,correct=float(new.trace().real),
        negative_control=float(wrong.trace().real),error=trace_norm(new-rho))
if __name__=='__main__':
    rows=[check(d,877+d,z) for d in (2,3,4,5) for z in (True,False)]
    report=dict(tests=rows,max_error=max(r['error'] for r in rows))
    print(report['max_error'],rows[4])
    (ROOT/'runs'/'reference.json').write_text(json.dumps(report,indent=2)+'\n')
