"""Release the sites and two independent axial strains for selected starts."""
from pathlib import Path
import json,sys
import numpy as np
from scipy.optimize import minimize
from rectangular import compile_kernel,Diagram
from perturb import canonical
from classify import profile

def records(path):
    return [json.loads(s) for s in Path(path).read_text().splitlines()]

def select(masks,twists):
    def best(table,key):
        return min((s for s in table if key(s)),key=lambda s:s['flat'])
    # Two assignments, plus the best ordinary and changed-count start
    # for each of the two coincidence rotations.
    first=best(masks,lambda r:True)
    yield first
    yield best(masks,lambda r:r['N']!=first['N'])
    for turn in (0,1):
        group=[r for r in twists if r['name'].startswith(f'twist-{turn}-')]
        yield best(group,lambda r:r['N']==40)
        yield best(group,lambda r:r['N']!=40)

def test(D,u):
    # Exclude symmetry ties from the two-sided difference test.
    rng=np.random.default_rng(274)
    v=u+rng.standard_normal(len(u))*.004
    value,g,h=D.solve(v)
    for part in ('positions','shape'):
        e=rng.standard_normal(len(v))
        if part=='positions':e[-2:]=0.
        else:e[:-2]=0.
        e/=np.linalg.norm(e)
        step=1.7e-6
        slope=(D.solve(v+e*step)[0]-D.solve(v-e*step)[0])/(2*step)
        print('derivative',part,format(e@g,'.12g'),format(slope,'.12g'),flush=True)
        assert abs(slope-e@g)<5e-7

def refine(r,fn):
    X=np.array(r['positions']);L=np.array(r['periods'])
    D=Diagram(L,fn)
    u=D.parameters(X)
    test(D,u)
    initial,g,h=D.solve(u)
    assert abs(initial-r['flat'])<1e-8
    # A small repeatable perturbation releases symmetry before the minimization.
    rng=np.random.default_rng(983)
    start=u+rng.normal(size=len(u))*.002
    opt=minimize(D.value,start,method='L-BFGS-B',jac=True,
            bounds=[(None,None)]*(len(u)-2)+[(-.14,.14)]*2,
            options=dict(maxiter=90,maxls=22,ftol=5e-14,gtol=5e-8))
    X,L=D.physical(opt.x)
    X=canonical(X,L)
    A,g,h=D.solve(opt.x)
    out=dict(name=r['name'],N=len(X),initial=initial,flat=float(A),
             calls=int(opt.nfev),failures=D.fail,norm=float(np.linalg.norm(g)),
             status=str(opt.message),strain=opt.x[-2:].tolist(),
             positions=X.tolist(),periods=L.tolist(),weights=h.tolist())
    out['profile']=profile(out)
    print(r['name'],len(X),'start',initial,'flat',A,'norm',out['norm'],
          'calls',out['calls'],'failures',D.fail,out['profile']['cells'],
          out['profile']['shortest'],flush=True)
    return out

def run(path,masks,twists):
    fn=compile_kernel()
    targets=list(select(records(masks),records(twists)))
    with Path(path).open('x') as f:
        for r in targets:
            out=refine(r,fn)
            f.write(json.dumps(out,separators=(',',':'),allow_nan=False)+'\n');f.flush()

if __name__=='__main__':run(*sys.argv[1:])
