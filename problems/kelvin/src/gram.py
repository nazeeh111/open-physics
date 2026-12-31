"""Search a local positive quadratic decomposition. This step is a heuristic, not the verifier."""
import numpy as np
from flat import local,jets,cell
import sys
def incidence():
    ids={}
    blocks=[]
    for i in range(8):
        c=cell(i);n=len(c.indices)
        ar=np.empty((n,n),int)
        for j,k in np.ndindex(ar.shape):
            key=(int(c.indices[j]),int(c.indices[k]),*map(int,c.shifts[k]-c.shifts[j]))
            ar[j,k]=ids.setdefault(key,len(ids))
        blocks.append((16*ar[:,None,:,None]+np.arange(16).reshape(1,4,1,4)).reshape((4*n,4*n)))
    return ids,blocks
def search(penalty,scale,floor,iters,verbose=True):
    H,_=local(penalty,scale)
    ids,I=incidence()
    J=np.concatenate([a.ravel() for a in I])
    C=np.bincount(J)
    def assemble(A):
        return np.bincount(J,weights=np.concatenate([a.ravel() for a in A]))
    R=assemble(H)
    def match(G):
        e=(R-assemble(G))/C
        return [g+e[i] for g,i in zip(G,I)]
    Q=[np.linalg.qr(jets(i),mode='complete')[0][:,7:] for i in range(8)]
    def pos(G):
        A=[]; low=1e20
        for x,q in zip(G,Q):
            y=q.T@x@q
            a,b=np.linalg.eigh((y+y.T)*.5)
            low=min(low,a[0])
            v=q@b
            A.append((v*a.clip(min=floor))@v.T)
        return A,low
    X=match([np.zeros_like(h) for h in H])
    for it in range(iters):
        P,low=pos(X)
        Y=match([2*p-x for p,x in zip(P,X)])
        X=[x+y-p for x,y,p in zip(X,Y,P)]
        if it%50==0 or it==iters-1:
            z=max(abs(R-assemble(P)))
            if verbose: print('iter maxerr low unproj l2',it,z,low,sum((x*x).sum() for x in X)**.5,flush=True)
            if z<1e-11: break
    if z<1e-7:
        np.savez('.scratch/candidate.npz',*P,penalty=penalty,scale=scale,floor=floor)
    return P,z
if __name__=='__main__':
    search(*map(float,sys.argv[1:4]),int(sys.argv[4]))
