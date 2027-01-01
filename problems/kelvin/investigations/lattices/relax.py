"""Rebuild candidate diagrams independently and run Kelvin's native film chart."""
import argparse,json
from collections import Counter
from pathlib import Path
import numpy as np
from film import triples,shape,lag_inv
from stacks import equal,incidence,Chart

def data(path):
    with open(path) as f:return [json.loads(line) for line in f]

def sites(r):
    if 'points' in r:return np.array(r['points']),np.array(r['periods'])
    from screen import decode
    S=decode(r)
    # Use the same marking for all calls, including coordinates close to zero.
    return (S.pos(r['u'])+1e-10)%S.a-1e-10,np.eye(3)*S.a

def counts(items):
    return dict(sorted(Counter(items).items()))

def prepare(r):
    X,L=sites(r)
    Y,h=equal(X,L)
    V,F=incidence(X,L,Y)
    flat=float(np.mean([y[1] for y in Y]))
    if 'flat' in r:assert abs(flat-r['flat'])<1e-8
    d=dict(name=r['name'],N=len(X),flat=flat,
           cells=counts(len(y[3]) for y in Y),faces=counts(len(f[3]) for f in F),
           smallest_face=min(f[3] for y in Y for f in y[3]),
           smallest_edge=min(float(np.linalg.norm(V[i]-V[j]+(t-s)@L))
                    for *_,f in F for (i,t),(j,s) in zip(f,f[1:]+f[:1])),
           volumes=max(abs(y[0]-1) for y in Y),
           points=X.tolist(),periods=L.tolist())
    return d,(X,L,V,F)

def cone_min(c,z):
    """Floating-point Bernstein coefficients of (P-site).(Pu x Pv) for each side."""
    x,T=z
    P=(c.Q+(c.E@x).reshape(c.Q.shape))@T
    D=3*c.p-2
    L=np.array(triples(D))/D
    q,u,v=shape(c.p,L)
    normal=np.cross(u@P,v@P)
    vals=[np.sum((q@P-(c.os[:,i]@T)[:,None,:])*normal,axis=2)*(1-2*i)
          for i in range(2)]
    return float(np.min(np.array(vals)@lag_inv(D).T))

def solve(raw,p,verbose):
    c=Chart(*raw,p)
    result,z,pr=c.solve(verbose)
    S,v,A,low=c.evaluate(z,pr,11,0)
    result.update(area_q11=float(S),quadrature_change=float(abs(S-result['cost'])),
                  volume_error_q11=float(max(abs(v-1))),cone_coeff_min=cone_min(c,z))
    assert result['cone_coeff_min']>0 and low>0
    assert abs(S-A.mean())<1e-10 and result['volume_error_q11']<1e-8
    return result

def run(input_,output,selected,verbose=False):
    out=Path(output)
    assert not out.exists(),f'{out} already exists'
    candidates={r['name']:r for r in data(input_)}
    with out.open('x') as f:
        for name in selected:
            r=candidates[name]
            d=dict(name=name)
            try:
                d,raw=prepare(r)
                print(name,d['N'],d['cells'],d['faces'],d['flat'],flush=True)
                for p in (1,2):
                    m=d['p'+str(p)]=solve(raw,p,verbose)
                    print('degree',p,'area',m['area_q11'],'volume',m['volume_error_q11'],
                          'cone',m['cone_coeff_min'],flush=True)
            except Exception as ex:
                d['issue']=repr(ex)
                print('issue',repr(ex),flush=True)
                if verbose:raise
            f.write(json.dumps(d,separators=(',',':'),allow_nan=False)+'\n')
            f.flush()

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('input')
    ap.add_argument('output')
    ap.add_argument('selected',nargs='+')
    ap.add_argument('--verbose',action='store_true')
    a=ap.parse_args()
    run(a.input,a.output,a.selected,a.verbose)
