"""Independent, translation-equivariant finite elements for Plateau films on a periodic A15 graph.
Coordinates and displacements use the same lift on the two sides of every face.
"""
from geometry import *
import scipy.sparse as sp
from math import factorial
from itertools import product,permutations
def canon(x):return lattice_key(x)[0]
def unit(v):return v/np.linalg.norm(v)
def cubic():
    G=[]
    for p in permutations(range(3)):
        for s in product([-1,1],repeat=3):
            R=np.eye(3)[list(p)]*np.array(s)[:,None]
            for h in [0,1]:
                if {canon(R@r+h) for r in S}=={canon(r) for r in S}:
                    G.append((R,h))
    assert len(G)==48
    return G
def triples(n):
    return [(n-i-j,i,j) for i in range(n+1) for j in range(n+1-i)]
def pieces(n):
    """Positive fan coordinates (center,A,B), preserving the A ↔ B symmetry."""
    T=[]
    for i in range(n):
        for j in range(n-i):
            def r(a,b):return [n-a-b,a,b]
            T.append([r(i,j),r(i+1,j),r(i,j+1)])
            if i+j+1<n:T.append([r(i+1,j+1),r(i,j+1),r(i+1,j)])
    return np.array(T)
def bern(p,L):
    return np.stack([factorial(p)/(factorial(a)*factorial(b)*factorial(c))*L[:,0]**a*L[:,1]**b*L[:,2]**c
                     for a,b,c in triples(p)],axis=1)
@lru_cache(None)
def lag_inv(p):return np.linalg.inv(bern(p,np.array(triples(p))/p))
def shape(p,L):
    B=bern(p,L)
    D=bern(p-1,L)
    g=np.zeros((2,len(L),B.shape[1]))
    ind={x:i for i,x in enumerate(triples(p))}
    for j,x in enumerate(triples(p-1)):
        for d in range(3):
            z=list(x);z[d]+=1
            if d==0:g[:,:,ind[tuple(z)]]-=p*D[:,j]
            else:g[d-1,:,ind[tuple(z)]]+=p*D[:,j]
    return np.array([B,*g])@lag_inv(p)
@lru_cache(None)
def rule(p,q):
    z,w=np.polynomial.legendre.leggauss(q);z=(z+1)*.5;w=w*.5
    h,t=np.meshgrid(z,z,indexing='ij')
    L=np.array([1-h,h*(1-t),h*t]).reshape(3,-1).T
    weights=(np.outer(w,w)*h).ravel()
    return weights,shape(p,L)
class Foam:
    """Global node table with separate coordinates for vertices, transverse edge and normal face motion."""
    def __init__(self,p,n):
        self.p=p;self.n=n;N=p*n;self.N=N
        self.V,self.faces=torus()
        self.raw=[];self.types=[];self.frame=[];self.keys={};self.base=[];self.ids=[];self.labels=[]
        self.parents=[];self.facesets=[set() for _ in self.faces]
        self.tri=[];self.shift=[];self.owner=[];self.macros=[]
        for v in self.V:self.node(v,np.eye(3),[])
        triind=np.array(triples(p))
        sub=triind[None,:,:]@pieces(n)
        self.barys=sub
        for f,(i,j,h,vs) in enumerate(self.faces):
            normal=unit(S[j]+2*h-S[i])
            Y=np.array([self.V[k]+2*sh for k,sh in vs]);center=Y.mean(axis=0)
            for l,((v,t),(u,r)) in enumerate(zip(vs,vs[1:]+vs[:1])):
                A=self.V[v]+2*t;B=self.V[u]+2*r
                d=unit(B-A);b1=unit(np.cross(d,np.eye(3)[np.argmin(abs(d))]))
                E=np.stack([b1,np.cross(d,b1)],axis=1)
                edge=[(v,t)]
                for m in range(1,N):
                    a=m/N
                    edge.append(self.node((1-a)*A+a*B,E,[(v,t,1-a),(u,r,a)]))
                edge.append((u,r))
                tab={}
                for c,a,b in triples(N):
                    if c==0:
                        tab[c,a,b]=edge[b];continue
                    rad=(a+b)/N; den=len(vs)
                    par=[(k,z,(c/N)/den) for k,z in vs]
                    if a+b:
                        m,rem=divmod(b*N,a+b)
                        par.append((*edge[m],rad-rem/N))
                        if rem:par.append((*edge[m+1],rem/N))
                    tab[c,a,b]=self.node((c*center+a*A+b*B)/N,normal[:,None],par)
                self.facesets[f].update(k for k,t in tab.values())
                self.macros.append([f,l])
                for part in sub:
                    g=[tab[tuple(x)] for x in part]
                    self.tri.append([k for k,t in g]); self.shift.append([t for k,t in g]);self.owner.append(f)
        self.raw=np.array(self.raw);self.frame=list(self.frame)
        self.tri=np.array(self.tri);self.shift=np.array(self.shift);self.owner=np.array(self.owner)
        self.offset=np.cumsum([0]+self.types);self.ndof=self.offset[-1]
        self.G=cubic()
        self.sym,self.reps,self.mult=self.symmetry()
        self.primitive=self.moving()
        self.transform=(self.primitive@self.sym).tocsr()
        self.transform.eliminate_zeros()
        self.selected=(self.reps[:,None]*n*n+np.arange(n*n)).ravel()
        self.X0=self.raw[self.tri]+2*self.shift
    def node(self,y,B,par):
        key,o=lattice_key(y)
        if key not in self.keys:
            k=len(self.raw);self.keys[key]=k;self.raw.append(y-2*o);self.frame.append(B)
            self.types.append(B.shape[1]);self.parents.append([(v,t-o,a) for v,t,a in par if abs(a)>1e-15])
        else:k=self.keys[key];assert self.types[k]==B.shape[1]
        return k,o
    def symmetry(self):
        done=set();I=[];J=[];Z=[];cols=0
        for i,x in enumerate(self.raw):
            if i in done:continue
            maps={}
            for R,h in self.G:
                k=self.keys[canon(R@x+h)]
                maps[k]=maps.get(k,0)+(self.frame[k].T@R@self.frame[i])
            done.update(maps)
            U,s,_=np.linalg.svd(maps[i])
            P=U[:,s>1e-5]
            for k,M in maps.items():
                A=M@P*len(maps)/48
                for a,b in zip(*np.where(abs(A)>1e-12)):
                    I.append(self.offset[k]+a);J.append(cols+b);Z.append(A[a,b])
            cols+=P.shape[1]
        sy=sp.coo_matrix((Z,(I,J)),shape=(self.ndof,cols)).tocsr()
        # Orbits are found on the macro fan before polynomial subdivision.
        ctr=self.Xcentroids()
        which={canon(x):k for k,x in enumerate(ctr)}
        assert len(which)==len(ctr)
        orbit=[];done=set();mult=[]
        for k,r in enumerate(ctr):
            if k in done:continue
            seen={which[canon(R@r+h)] for R,h in self.G}
            done.update(seen);orbit.append(k);mult.append(len(seen))
        return sy,np.array(orbit),np.array(mult)
    def Xcentroids(self):
        Y=[]
        for f,l in self.macros:
            vs=self.faces[f][3]
            r=np.array([self.V[k]+2*z for k,z in vs])
            Y.append((r.mean(axis=0)+r[l]+r[(l+1)%len(r)])/3)
        return Y
    def moving(self,q=None):
        # Local coordinate increments, plus a linear extension from the boundary.
        # Edges depend on vertices. Interior points depend on vertices and at most two edge points.
        I=[];J=[];Z=[]
        for i,B in enumerate(self.frame):
            links=[(i,np.zeros(3,dtype=int),1.)]+self.parents[i]
            for j,t,a in self.parents[i]:
                links.extend((k,t+u,a*b) for k,u,b in self.parents[j])
            for k,t,a in links:
                if q is not None:a*=np.exp(1j*np.dot(t,q))
                for d in range(self.types[k]):
                    for r,z in enumerate(self.frame[k][:,d]):
                        if abs(z)>1e-15:
                            I.append(3*i+r);J.append(self.offset[k]+d);Z.append(a*z)
        return sp.coo_matrix((Z,(I,J)),shape=(3*len(self.raw),self.ndof)).tocsr()
    def lifted(self,x,idx=None):
        if idx is None:idx=slice(None)
        return self.X0[idx]+(self.transform@x).reshape((-1,3))[self.tri[idx]]
    def report(self):
        print('p n',self.p,self.n,'patches',len(self.tri),'dofs',self.ndof,'symmetric',self.sym.shape[1],
            'orbits',len(self.reps),'sizes',self.mult,'nodes',len(self.raw),flush=True)
def skew(t):
    a,b,c=np.moveaxis(t,-1,0);z=a*0
    return np.stack([z,-c,b,c,z,-a,-b,a,z],axis=-1).reshape(t.shape[:-1]+(3,3))
def integrate(X,p,q,pressure,order=2):
    """Physical interface area minus pressure jump times volume (summed on a closed complex).
    Hessian includes the geometric stress term. Quadrature weights sum to one half.
    X: [element,node,xyz] in a consistent lift. Pressure may vary with oriented face.
    """
    wt,(l,r,s)=rule(p,q)
    x,a,b=(np.einsum('ij,tjk->tik',T,X,optimize=True) for T in (l,r,s))
    J=np.cross(a,b)
    y=np.linalg.norm(J,axis=2)
    n=J/y[:,:,None]
    A=y@wt;V=np.einsum('tki,tki,k->t',x,J,wt)/3
    ret=[A,V]
    if not order:return ret
    def grad(D,R):
        return np.einsum('kn,tki->tni',D*wt[:,None],R,optimize=True)
    G=grad(r,np.cross(b,n))+grad(s,np.cross(n,a))
    W=grad(l,J)
    ret.extend((G,W))
    if order<2:return ret
    # Projection derivatives of J, equivalent to cross-product Jacobians.
    da=-skew(b);db=skew(a)
    proj=(np.eye(3)-n[:,:,:,None]*n[:,:,None,:])/y[:,:,None,None]
    u=da.swapaxes(-2,-1)@proj;v=db.swapaxes(-2,-1)@proj
    def gram(P,Q,Z):
        return np.einsum('ki,kj,tkrs,k->tirjs',P,Q,Z,wt,optimize=True)
    H=gram(r,r,u@da)+gram(s,s,v@db)
    L=gram(r,s,u@db-skew(n))
    H+=L+L.transpose(0,3,4,1,2)
    K=gram(l,r,da)+gram(l,s,db)
    H-=(K+K.transpose(0,3,4,1,2))*(np.broadcast_to(pressure,(len(X),))*.5)[:,None,None,None,None]
    ret.append(H)
    return ret
class Relax:
    def __init__(self,F,q=None):
        self.f=F;self.q=q or (F.p+3)
        self.sel=F.selected
        self.vol=np.array([F.faces[k][0]<2 for k in F.owner[self.sel]])
        self.m=np.repeat(F.mult,F.n**2)
        assert sum(self.m)==len(F.tri)
        self.sub=np.array([S[F.faces[k][0]] for k in F.owner[self.sel]])[:,None,:]
        self.E=F.transform[(3*F.tri[self.sel,:,None]+np.arange(3)).ravel()]
    def compute(self,x,pr,order=2):
        X=self.f.lifted(x,self.sel)-self.sub
        A=0;V=0;G=[];B=[];L=[]
        for t in range(0,len(X),64):
            sl=slice(t,t+64); W=self.m[sl];D=self.vol[sl]
            z=integrate(X[sl],self.f.p,self.q,D*pr,order)
            A+=W@z[0];V+=(W*D)@z[1]
            if order:
                G.extend(W[:,None,None]*z[2]); B.extend((W*D)[:,None,None]*z[3])
            if order>1:
                M=z[4].reshape((len(W),3*X.shape[1],3*X.shape[1]))
                L.extend(W[:,None,None]*M)
        ret=[A,V]
        if order:
            ret.extend((self.E.T@np.ravel(G),self.E.T@np.ravel(B)))
        if order>1:
            H=sp.bsr_matrix((np.array(L),np.arange(len(L)),np.arange(len(L)+1)))
            ret.append((self.E.T@(H@self.E)).tocsc())
        return ret
    def solve(self,x=None,pr=.15,iters=12,quiet=False):
        if x is None:x=np.zeros(self.E.shape[1])
        for k in range(iters):
            A,V,g,b,H=self.compute(x,pr)
            r=g-pr*b
            if not quiet: print('step %d  S %.13f  V12-2 %.2g  p %.10f  res %.3g'%(k,A/4,V-2,pr,max(abs(r))),flush=True)
            if max(max(abs(r)),abs(V-2))<2e-12: break
            D=sp.bmat([[H,b[:,None]], [b[None,:],None]],format='csc')
            d=sp.linalg.spsolve(D,-np.r_[r,V-2])
            x=x+d[:-1];pr-=d[-1]
        return x,pr
if __name__=='__main__':
    import sys,time
    for pair in sys.argv[1:]:
        start=time.time()
        p,n=map(int,pair.split(','))
        f=Foam(p,n);f.report()
        R=Relax(f)
        x,pr=R.solve()
        A,V=Relax(f,p+7).compute(x,pr,0)
        print('fine area',A/4,'V12',V, 'time',time.time()-start,flush=True)
        np.savez('.scratch/film_%d_%d.npz'%(p,n),x=x,pr=pr,X=f.lifted(x),p=p,n=n)
