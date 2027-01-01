"""Compute unit-volume periodic starting cells and relax the project film chart."""
from pathlib import Path
import json,sys
import numpy as np
from stacks import Chart
from lattice import crossing,summarize

def save(path,X,L,c,z):
    # Local fan nodes and their lifts. Each wall occurs only once.
    u,T=z
    nodes=(c.Q+(c.E@u).reshape(c.Q.shape))@T
    neighbors=np.array([[i,j,*s,len(face)] for i,j,s,face in c.faces],dtype=np.int32)
    with Path(path).open('xb') as f:
        np.savez_compressed(f,sites=X@T,periods=L@T,faces=neighbors,nodes=nodes)

def run(path,name,X,L,levels=(1,2)):
    r,raw=summarize(X,L)
    r['name']=name
    r['positions']=X.tolist()
    r['periods']=L.tolist()
    print(name,r['N'],r['flat'],r['cells'],r['faces'],'min edge',r['min_edge'],flush=True)
    for p in levels:
        c=Chart(*raw,p)
        try:
            out,z,pr=c.solve()
        except ArithmeticError as issue:
            r['issue']=str(issue)
            print(name,'p',p,'issue',str(issue),flush=True)
            break
        r['p'+str(p)]=out
        r['p'+str(p)]['pressure']=pr.tolist()
        print(name,p,out['cost'],out['residue'],out['volume_error'],flush=True)
        if p==2:
            dest=Path(path).parent/(name+'.npz')
            save(dest,X,L,c,z)
    with Path(path).open('a') as f:f.write(json.dumps(r,separators=(',',':'),allow_nan=False)+'\n')
    return r

if __name__=='__main__':
    path=Path(sys.argv[1])
    assert not path.exists()
    for arg in sys.argv[2:]:
        m,n=map(int,arg.split(','))
        X,L,names=crossing(m,n)
        run(path,f'cross-{m}-{n}',X,L)
