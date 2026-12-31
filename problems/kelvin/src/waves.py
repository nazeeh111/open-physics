"""Chamber-wise second variations for the curved polynomial model."""
import numpy as np
from film import *
from pathlib import Path
import time,sys,json
def load(p,n):
    f=Foam(p,n)
    path=Path('.scratch/film_%d_%d.npz'%(p,n))
    if path.exists():
        with np.load(path) as z:
            x=z['x'];pr=z['pr'].item()
            assert abs(f.lifted(x)-z['X']).max()<2e-11
    else:x,pr=Relax(f).solve()
    return f,x,pr
class Chamber:
    def __init__(self,F,i):
        self.i=i
        self.face=[]
        pts={}
        for j,(a,b,t,_) in enumerate(F.faces):
            if i not in (a,b):continue
            side=int(b==i)
            self.face.append((j,1-2*side))
            for k in F.facesets[j]:
                sh=np.rint((S[i]-F.raw[k])/2).astype(int)
                assert np.linalg.norm(F.raw[k]+2*sh-S[i])<.8
                pts[k]=sh
        self.nodes=sorted(pts)
        self.types=np.array([F.types[k] for k in self.nodes])
        self.ind=np.concatenate([np.arange(F.offset[k],F.offset[k+1]) for k in self.nodes])
        self.sh=np.repeat(np.stack([pts[k] for k in self.nodes]),self.types,axis=0)
        self.T=np.zeros((len(self.ind),3))
        w=np.count_nonzero(self.types==3)
        assert w==(20 if i<2 else 24)
        self.T[:3*w]=np.tile(np.eye(3),(w,1))
        self.range=3*w
        self.V=np.zeros(len(self.ind))
        self.G=np.zeros_like(self.V)
        self.A=np.zeros((len(self.ind),len(self.ind)))
        self.B=np.zeros_like(self.A)
    def add(self,idx,sgn,Hv,Ha,v,g):
        I=np.searchsorted(self.ind,idx)
        assert np.all(self.ind[I]==idx)
        self.V[I]+=sgn*v
        self.G[I]+=.5*g
        self.A[np.ix_(I,I)]+=.5*Ha
        self.B[np.ix_(I,I)]+=sgn*Hv
    def h(self,pr,base=0,penalty=1):
        return self.A-(base+pr*(self.i<2))*self.B+penalty*np.outer(self.V,self.V)
    def matrix(self,q):
        return np.exp(1j*self.sh@q)
    def assemble(self,H,q):
        a=self.matrix(q);return a[:,None].conj()*H*a[None,:]
def chambers(f,x,pr,q=None):
    out=[Chamber(f,i) for i in range(8)];q=q or (f.p+4)
    for j,(a,b,t,_) in enumerate(f.faces):
        idx=np.flatnonzero(f.owner==j);m=len(idx);d=f.tri.shape[1]*3
        X=f.lifted(x,idx)
        E=f.primitive[(3*f.tri[idx,:,None]+np.arange(3)).ravel()]
        J=np.unique(E.indices)
        E=E[:,J]
        _,_,g,v,M=integrate(X,f.p,q,0,2)
        K=integrate(X,f.p,q,1,2)[4]
        def push(D):
            L=sp.bsr_matrix((D.reshape(m,d,d),np.arange(m),np.arange(m+1)))
            return (E.T@(L@E)).toarray()
        data=push(M-K),push(M),E.T@v.ravel(),E.T@g.ravel()
        out[a].add(J,1,*data)
        out[b].add(J,-1,*data)
    r=np.zeros(f.ndof)
    for y in out:r[y.ind]+=y.G-(y.i<2)*pr*y.V
    z=max(abs(r))
    print('max full projected force',z,'translation residual',max(abs(y.h(pr)@y.T).max() for y in out),flush=True)
    assert z<2e-5
    return out
def incidence(C,n):
    ind=[]
    for c in C:
        h=c.sh
        off=(h[None,:,:]-h[:,None,:])@np.array([1,5,25])+62
        ind.append(((off*n+c.ind[:,None])*n+c.ind[None,:]).ravel())
    _,i,m=np.unique(np.concatenate(ind),return_inverse=True,return_counts=True)
    return [x.reshape(c.A.shape) for x,c in zip(np.split(i,np.cumsum([len(a) for a in ind])[:-1]),C)],m
def cellgram(C,n,pr,base,penalty,delta,niter,out=None):
    keys,m=incidence(C,n)
    def sumup(Y):return np.bincount(np.concatenate([k.ravel() for k in keys]),weights=np.concatenate([y.ravel() for y in Y]))
    def project(X):
        Y=[];a=1e6
        for c,B in zip(C,X):
            P=c.T
            d=c.range/3
            Z=B-P@(P.T@B/d)
            Z=Z-(Z@P)@P.T/d
            w,q=np.linalg.eigh((Z+Z.T)/2+(P@P.T)/d)
            a=min(a,w[0])
            n=np.searchsorted(w,delta)
            Y.append(Z+(q[:,:n]*(delta-w[:n]))@q[:,:n].T)
        return Y,a
    A=[c.h(pr,base,penalty) for c in C]
    X=[B.copy() for B in A]
    target=sumup(A)
    for k in range(niter+1):
        Y,z=project(X)
        D=[2*y-x for x,y in zip(X,Y)]
        diff=(target-sumup(D))/m
        X=[y+diff[j] for y,j in zip(Y,keys)]
        if k in [0,1,2,5,10] or k%25==0 or k==niter:
            error=max(abs(target-sumup(Y)))
            print('iter',k,'err',error,'mineig',z,flush=True)
            if error<1e-10:break
    if out:np.savez(out,*Y,error=error)
    return error
def symbol(C,n,pr,q,penalty=0):
    H=np.zeros((n,n),complex);B=np.zeros((8,n),complex)
    for c in C:
        a=c.matrix(q)
        H[np.ix_(c.ind,c.ind)]+=a[:,None].conj()*c.h(pr,0,penalty)*a
        B[c.i,c.ind]=a*c.V
    return (H+H.conj().T)*.5,B
def sample(f,C,pr,q,save=False):
    H,B=symbol(C,f.ndof,pr,q)
    U,s,V=np.linalg.svd(B,full_matrices=False)
    W=V[s>1e-10]
    # Shift only the normal complement of the constraints, so the low spectrum is physical.
    D=H@W.conj().T
    H-=D@W
    H-=W.conj().T@(W@H)
    H+=40*W.conj().T@W
    import scipy.linalg
    a,v=scipy.linalg.eigh(H,subset_by_index=(0,7),driver='evr')
    if save:return a,v
    assert abs(B@v).max()<1e-7
    return a
if __name__=='__main__':
    p,n=map(int,sys.argv[1:3])
    f,x,pr=load(p,n);f.report()
    C=chambers(f,x,pr)
    for base in [0.,1.,1.5,1.7,1.9,2.,2.5]:
        for c in [C[0],C[2]]:
            e=np.linalg.eigvalsh(c.h(pr,base,1))
            print('base',base,'dim',len(c.ind),'negative',sum(e<-1e-9),'min',e[:5],flush=True)
    for q in [[0,0,0],[1,0,0],[1,1,0],[1,1,1],[.5,0,0],[.25,.125,.0625],[.01,0,0]]:
        print(q,sample(f,C,pr,np.pi*np.array(q))[:6],flush=True)
    if len(sys.argv)>3: cellgram(C,f.ndof,pr,1.7,1,.0005,int(sys.argv[3]),'.scratch/cellpool%d.npz'%p)
