"""Constrained Bloch analysis in the curved fan chart. Numerical, not used as a theorem."""
from waves import load
from film import integrate,rule
from geometry import S
import scipy.sparse as sp
import scipy.sparse.linalg as spla
import numpy as np
import time,json,sys
from pathlib import Path

def assemble(f,x,pressure):
    N=f.ndof;imp=lambda:sp.csr_matrix((N,27*N))
    ctrl=np.repeat(f.raw,f.types,axis=0)
    H=imp();M=imp();B=np.zeros((8,N));G=np.zeros(N)
    A=np.zeros((8,8));P=np.r_[np.full(2,pressure),np.zeros(6)]
    a=np.array([f.faces[j][0] for j in f.owner]);b=np.array([f.faces[j][1] for j in f.owner])
    q=f.p+4;w,(l,r,s)=rule(f.p,q)
    A0=0
    for face,(i,j,tilt,vs) in enumerate(f.faces):
        sl=np.flatnonzero(f.owner==face)
        e=np.rint((S[i]-ctrl)/2).astype(np.int32)
        X=f.lifted(x,sl)
        t,m,_=X.shape
        E=f.primitive[(3*f.tri[sl,:,None]+np.arange(3)).ravel()]
        ai=a[sl];bi=b[sl]
        C=np.eye(8)[ai]-np.eye(8)[bi]
        pr=C@P
        area,v,g,F,K=integrate(X,f.p,q,pr,2)
        A0+=area.sum()
        G+=E.T@(g-pr[:,None,None]*F).ravel()
        B+=(E.T@(C[:,None,None,:]*F[:,:,:,None]).reshape(-1,8)).T
        def push(Y):
            Z=sp.bsr_matrix((Y.reshape(t,m*3,m*3),np.arange(t),np.arange(t+1)))
            R=(E.T@(Z@E)).tocoo()
            offsets=e[R.col]-e[R.row]
            assert abs(offsets).max()<=1
            return sp.csr_matrix((R.data,(R.row,R.col+(13+offsets@np.array([1,3,9]))*N)),shape=(N,27*N))
        H+=push(K)
        J=np.cross(r@X,s@X)
        L=J/np.sqrt(np.linalg.norm(J,axis=2)[:,:,None])
        mass=np.einsum('tqi,tqj,qa,qb,q->taibj',L,L,l,l,w,optimize=True)
        M+=push(mass)
    assert abs(G).max()<1e-6
    print('assembled',N,'area',A0/4,'stationary',abs(G).max(), 'nonzeros',H.nnz,M.nnz,flush=True)
    return Spectrum(ctrl,H,M,sp.csr_matrix(B))
class Spectrum:
    def __init__(self,X,H,M,B):
        self.X=X; self.H=H; self.M=M; self.B=B
        self.data=[]
        for A,R in [(H,X),(M,X),(B,S)]:
            I=np.repeat(np.arange(len(R)),np.diff(A.indptr))
            J=A.indices%len(X)
            if A is B:
                y=(R[I]-X[J])/2
                assert abs(y-np.rint(y)).max()<.4
                t=np.rint(y).astype(np.int32)
            else:
                o=A.indices//len(X)
                t=np.stack([o%3,(o//3)%3,o//9],axis=1)-1
            self.data.append((t,I,J))
    def on(self,q):
        q=np.asarray(q)
        special=abs(q-np.rint(q)).max()<1e-14
        def twist(A,E):
            T,I,J=E
            v=T@q
            phase=1-2*(np.rint(v).astype(int)%2) if special else np.exp(1j*np.pi*v)
            return sp.csr_matrix((A.data*phase,(I,J)),(A.shape[0],len(self.X)))
        return [twist(A,E) for A,E in zip((self.H,self.M,self.B),self.data)]
    def modes(self,q,k=7,shift=-.15,full=False):
        H,M,B=self.on(q);n=H.shape[0]
        if np.linalg.norm(q)<1e-12:B=B[1:]
        m=B.shape[0]
        K=sp.bmat([[H-shift*M,B.conj().T],[B,None]],format='csc')
        lu=spla.splu(K,permc_spec='COLAMD')
        def inv(x):
            return lu.solve(np.r_[x,np.zeros(m,dtype=H.dtype)])[:n]
        op=spla.LinearOperator((n,n),matvec=inv,dtype=H.dtype)
        z0=np.random.default_rng(260).standard_normal(n).astype(H.dtype)
        a,V=spla.eigsh(H,k=k,M=M,sigma=shift,OPinv=op,v0=z0,tol=5e-11,ncv=max(32,k*3))
        order=np.argsort(a);a=a[order];V=V[:,order]
        rhs=H@V-(M@V)*a
        R=rhs-B.conj().T@np.linalg.solve((B@B.conj().T).toarray(),B@rhs)
        error=float(max(np.linalg.norm(R,axis=0)))
        flux=float(abs(B@V).max())
        assert error<5e-6 and flux<5e-7,(error,flux)
        if full:return a,V
        return dict(q=list(map(float,q)),eigenvalues=a.tolist(),residual=error,flux=flux)
def ridge(n):
    P={'G':(0,0,0),'X':(1,0,0),'M':(1,1,0),'R':(1,1,1)}
    for a,b in zip('GXMRGM','XMRGMX'):
        if (a,b)==('M','X'):continue
        for r in np.linspace(0,1,n+1):
            yield tuple((1-r)*np.array(P[a])+r*np.array(P[b]))
    for r in np.linspace(0,1,n+1):yield (1.,r,r)
def run(p,n,count=0,samples=0):
    out=Path('results')/('wave_%d_%d.jsonl'%(p,n))
    f,x,pr=load(p,n);f.report()
    H=assemble(f,x,pr)
    Q=[(0.,0.,0.),(1.,0.,0.),(1.,1.,0.),(1.,1.,1.),(.5,0.,0.),(.25,.125,.0625),(.01,0.,0.),(.01,.01,.01)]
    if count:
        Q+=list(ridge(count))
        Q+=[(1/m,0,0) for m in [10,20,50,100,250,1000]]
        Q+=list(map(tuple,np.sort(np.random.default_rng(289).random((samples,3)),axis=1)[:,::-1]))
    seen=set()
    if out.exists():
        seen={tuple(json.loads(y)['q']) for y in out.read_text().splitlines()}
    for q in Q:
        q=tuple(np.round(q,12))
        if q in seen:continue
        t=time.time();d=H.modes(q)
        # At Gamma and the zone corners, check the bottom of the ordinary
        # constrained spectrum as well, to guard against shift selection bias.
        if f.ndof<=1400 and all(u in (0,1) for u in q):
            import scipy.linalg
            A,M,B=H.on(q)
            Z=scipy.linalg.null_space(B.toarray())
            lam=scipy.linalg.eigvalsh(Z.T@(A@Z),Z.T@(M@Z),subset_by_index=(0,5))
            d['dense']=lam.tolist()
            assert abs(lam[0]-d['eigenvalues'][0])<1e-6
        if not any(q):assert max(abs(a) for a in d['eigenvalues'][:3])<1e-6
        print(p,n,len(seen),list(map(float,q)),np.round(d['eigenvalues'][:5],7),float('%.2f'%(time.time()-t)),flush=True)
        with out.open('a') as g:g.write(json.dumps(d,separators=(',',':'))+'\n')
        seen.add(q)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
