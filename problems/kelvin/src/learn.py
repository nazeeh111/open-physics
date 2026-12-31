"""Transparent finite-range models for the cost of cyclic strip arrangements."""
import numpy as np, json,itertools
from pathlib import Path
from collections import Counter
from campaign import lists
def motif(w):
    return min(w,w[::-1],w.swapcase(),w[::-1].swapcase())
def defects(w):
    return int(w[0].upper()=='T')+int(w[0].isupper()!=w[1].isupper())
def segs(w,k):
    return [(w*k)[i:i+k] for i in range(len(w))]
def raw(w):
    return [w.upper().count('T'),sum(e[0].isupper()!=e[1].isupper() for e in segs(w,2))]
def words(k):
    return [''.join(x) for x in itertools.product('STst',repeat=k)]
def fit(rows,k):
    A=rows[0]['p2']['cost']
    assert rows[0]['word']=='S'
    N=np.array([r['N'] for r in rows])
    n=sum(r['set']=='train' for r in rows)
    Y=np.array([r['p2']['cost']-A for r in rows])*N
    if k==0:
        X=N[:,None]*np.array([[r['rms']-rows[0]['rms']] for r in rows])
    elif k==1:X=np.array([raw(r['word']) for r in rows])
    else:
        cols=sorted({motif(w) for w in words(k)}-{'S'*k})
        def gen(w):
            d=Counter(map(motif,segs(w,k)))
            return [d[col] for col in cols]
        X=np.array([gen(r['word']) for r in rows])
    a,_,rank,_=np.linalg.lstsq(X[:n],Y[:n],rcond=1e-10)
    R=(X@a-Y)/N
    def error(v):
        return [float((np.mean(v*v))**.5),float(np.max(abs(v)))]
    tr,te=error(R[:n]),error(R[n:])
    print(k,len(a),rank,'train rms/max',*tr,'test rms/max',*te)
    if k<=1: print('coeffs',*a)
    info=dict(k=k,rank=int(rank),coeffs=a.tolist(),train=tr,test=te)
    if k<2:return info
    scale=10**9
    wt={k:int(round(scale*v)) for k,v in zip(cols,a)}
    wt['S'*k]=0
    E=[(w[:-1],w[1:],wt[motif(w)],defects(w)) for w in words(k)]
    def valid(mu):
        p={u:0 for u in words(k-1)}
        for _ in p:
            ok=True
            for u,v,b,d in E:
                t=p[u]+b-d*mu
                if t<p[v]:ok=False;p[v]=t
            if ok:return p
    lo=-scale;hi=scale
    while hi-lo>1:
        m=(hi+lo)//2
        if valid(m):lo=m
        else:hi=m
    p=valid(lo)
    print('edge floor',min(wt.values()),'per defect',lo,'min potential',min(p.values()))
    if k==3:
        cert={'scale':scale,'cost':wt,'lambda':lo,'p':p}
        assert lo>0
        Path('proofs/proxy.json').write_text(json.dumps(cert,sort_keys=True,indent=2)+'\n')
        info['holdout']={r['word']:[(float(y)/r['N']),float(e)] for y,e,r in zip(Y[n:],R[n:],rows[n:])}
    return info
if __name__=='__main__':
    rows=list(map(json.loads,Path('results/stacks.jsonl').read_text().splitlines()))
    assert [r['word'] for r in rows]==sum(lists(),[])
    assert all(np.isfinite(r['p2']['cost']) and abs(sum(r['p2']['site_area'])/r['N']-r['p2']['cost'])<1e-12 for r in rows)
    print('max KKT',max(r['p2']['residue'] for r in rows),'max vol',max(r['p2']['volume_error'] for r in rows))
    res=[fit(rows[1:],k) for k in range(5)]
    A=rows[1]['p2']['cost']
    for r in rows:
        w=r['word']; n=r['N']
        if w in ['bcc','S','T','Ss','ST','SS','SSST'] or w.count('S')+1==len(w) or set(w)=={'S','s'} and len(w)>=6:
            print(w,n,format(r['p1']['cost'],'.10f'),format(r['p2']['cost'],'.10f'),format((r['p2']['cost']-A)*n,'.9f'))
    Path('results/fit.json').write_text(json.dumps(res,indent=1)+'\n')
