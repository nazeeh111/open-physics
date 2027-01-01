"""Round a film chart to a shared integer lattice. The verifier uses only the output."""

if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')

import gzip,json,sys
from pathlib import Path
import numpy as np

def rounded(path):
    with np.load(path,allow_pickle=False) as f:
        X=f['sites'];L=f['periods'];F=f['faces'];Y=f['nodes']
    Q=10**11
    H=np.rint(Q*L).astype(np.int64)
    inv=np.linalg.inv(L)
    seen={}
    def point(x):
        t=np.floor(x@inv+1e-7).astype(np.int64)
        y=x-t@L
        key=tuple(np.rint(y*1e7).astype(np.int64))
        v=seen.setdefault(key,np.rint(y*Q).astype(np.int64))
        assert np.max(abs(v/Q-y))<1e-9
        return tuple(map(int,v+t@H))
    faces=[];j=0
    for i,k,x,y,z,m in F:
        nodes=[[point(v) for v in row] for row in Y[j:j+m]]
        j+=m
        ring=[]
        for a,b in zip(nodes,nodes[1:]+nodes[:1]):
            assert a[0]==b[0] and a[1]==b[3] and a[2]==b[5]
            ring.append([a[5],a[3],a[4]])
        faces.append([int(i),int(k),int(x),int(y),int(z),nodes[0][0],ring])
    assert j==len(Y)
    return dict(periods=H.tolist(),sites=np.rint(X*Q).astype(np.int64).tolist(),faces=faces)

if __name__=='__main__':
    source,dest=sys.argv[1:]
    data=rounded(source)
    with Path(dest).open('xb') as file:
        file.write(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
