"""Square and triangle strips with binary layer registrations, periodic power starts.
Use S,T for horizontal-edge sites at height 1/2, s,t for the exchanged layers.
Changing case between rows suppresses the shared horizontal-edge site.
"""
import itertools,sys,time,json
from collections import Counter
import numpy as np
from scipy.spatial import HalfspaceIntersection,cKDTree
import scipy.sparse as sp
import scipy.linalg
from film import integrate,rule,unit

def stack(word,soft=1):
    r=0.;x=0.;P=[]
    for j,c in enumerate(word):
        h=.5*c.isupper();g=.5-h
        below=(c.isupper()!=word[j-1].isupper())
        above=(c.isupper()!=word[(j+1)%len(word)].isupper())
        def add(X,Y,Z):P.append([x+X,r+Y,Z])
        add(0,0,.25);add(0,0,.75)
        if not below:add(.5,0,h)
        if c.upper()=='S':
            a=1-soft*.072*(below+above)
            add(0,a/2,g)
            add(.25,a/2,h);add(.75,a/2,h)
            add(.5,a/4+soft*.025*below,g);add(.5,3*a/4-soft*.025*above,g)
        else:
            assert c.upper()=='T'
            a=np.sqrt(3)/2-soft*.07*(below+above)
            add(.5,a/3,g);add(0,2*a/3,g)
            add(.25,a/2,h);add(.75,a/2,h)
            x+=.5
        r+=a
    L=np.array([[1,0,0],[x%1,r,0],[0,0,1.]])
    scale=(len(P)/r)**(1/3)
    return ((np.array(P)@np.linalg.inv(L)+1e-13)%1-1e-13)@L*scale,L*scale
def bcc():
    a=2**(1/3)
    return np.array([[0,0,0],[.5,.5,.5]])*a,np.eye(3)*a

def shell(X,L):
    T=np.array(list(itertools.product(range(-2,3),repeat=3)))
    Y=(X+T[:,None,:]@L).reshape(-1,3)
    D,I=cKDTree(Y).query(X,k=44)
    return [(K%len(X),T[K//len(X)],Y[K]-x) for x,K in zip(X,I[:,1:])]
def area_cell(i,x,S,h):
    j,t,D=S
    b=((D*D).sum(axis=1)+h[i]-h[j])*.5
    assert b.min()>0
    c=HalfspaceIntersection(np.column_stack((D,-b)),np.zeros(3))
    Y=c.intersections
    n=len(Y)
    assert Y.shape[1]==3 and len(c.dual_facets)==n
    edges={}
    for k,S in enumerate(c.dual_facets):
        for p in S:edges.setdefault(p,[]).append(k)
    F=[];V=W=0
    for a,v in edges.items():
        w=Y[v]-Y[v].mean(axis=0)
        A=unit(w[0]);B=np.cross(unit(D[a]),A)
        u=np.asarray(v)[np.argsort(np.arctan2(w@B,w@A))]
        z=np.cross(Y[u],Y[np.roll(u,-1)]).sum(axis=0)
        dh=np.linalg.norm(D[a])
        area=(D[a]@z)*.5/dh
        assert area>0
        F.append((int(j[a]),t[a],u,area,area/(2*dh)))
        V+=b[a]*area/(3*dh);W+=area
    return V,W,Y+x,F
def equal(X,L):
    N=len(X)
    shell0=shell(X,L)
    h=np.zeros(N)
    for it in range(16):
        Y=[area_cell(i,x,s,h) for i,(x,s) in enumerate(zip(X,shell0))]
        v=np.array([z[0] for z in Y])
        assert abs(sum(v)-N)<1e-7
        if abs(v-1).max()<1e-11:break
        J=np.zeros((N,N))
        for i,z in enumerate(Y):
            for j,t,y,a,c in z[-1]:
                J[i,i]+=c;J[i,j]-=c
        h[1:]+=np.linalg.solve(J[1:,1:],1-v[1:])
    assert abs(v-1).max()<2e-10
    return Y,h
def incidence(X,L,Y):
    # Match both copies of each shared polygon in the lift.
    verts=[];tags={};faces=[];pairs={};IV=np.linalg.inv(L)
    for i,(_,_,Z,F) in enumerate(Y):
        idx=[]
        for z in Z:
            t=np.floor(z@IV+1e-8).astype(int);r=z-t@L
            k=tuple(np.rint(r*1e7).astype(int))
            if k not in tags:tags[k]=len(verts);verts.append(r)
            idx.append((tags[k],t))
        for j,t,f,a,c in F:
            v=[idx[w] for w in f]
            if (i,j,*t)>(j,i,*-t):continue
            faces.append((i,j,t,v))
    modes=Counter(k for i,j,t,f in faces for k,h in f)
    assert len(modes)==len(verts) and set(modes.values())=={6},('non-simple',Counter(modes.values()))
    assert len(faces)==len(verts)+len(X)
    return np.array(verts),faces
def init(name):
    X,L=bcc() if name=='bcc' else stack(name)
    Y,h=equal(X,L)
    V,F=incidence(X,L,Y)
    S=np.mean([z[1] for z in Y])
    counts=[len(z[-1]) for z in Y]
    hist=Counter(counts);e=Counter(len(f) for i,j,t,f in F)
    n=len(X)
    d=dict(N=n,flat=float(S),cells=dict(sorted(hist.items())),faces=dict(sorted(e.items())),
           rms=float(np.mean((np.array(counts)-13.39)**2)**.5),
           max_volume_error=max(abs(y[0]-1) for y in Y), weight_range=float(np.ptp(h)))
    return X,L,V,F,d
def shape_key(X,L):return tuple(np.round((X@np.linalg.inv(L)+.0001)%1,7))
class Chart:
    """An unrestricted periodic marked fan chart. p = 1 or 2."""
    def __init__(self,X,L,V,F,p):
        self.X=X;self.L=L;self.V=V;self.faces=F;self.p=p
        self.os=[];self.dof=3*len(V);self.keys={};self.edges=[]
        self.A=[];self.Q=[];self.left=[];self.right=[];self.n=len(X)
        I=[];J=[];W=[]
        def dof(k):
            u=self.dof;self.dof+=k
            return u
        def edge(i,j,a,b):
            k=shape_key((a+b)/2,L)
            if k not in self.keys:
                d=unit(a-b);e=unit(np.cross(d,np.eye(3)[np.argmin(abs(d))]))
                self.keys[k]=(dof(2),np.stack((e,np.cross(e,d)),axis=1))
                self.edges.append((i,j,b-a))
            return self.keys[k]
        def add(y,parents,mode=None):
            k=len(self.Q)*3
            self.Q.append(y)
            for i,w in parents:
                for s in range(3):I.append(k+s);J.append(3*i+s);W.append(w)
            if mode is not None:
                j,z=mode
                for a,b in np.ndindex(z.shape):
                    if z[a,b]:
                        I.append(k+a);J.append(j+b);W.append(z[a,b])
        for i,j,t,vs in F:
            r=X[j]+t@L;N=unit(r-X[i])[:,None];Y=[V[k]+o@L for k,o in vs]
            c=np.mean(Y,axis=0);f=len(vs);center=dof(1)
            partial=[(a,1/f) for a,o in vs]
            if p==2:rad=dof(f)
            for l,(a,o) in enumerate(vs):
                m=(l+1)%f;b=vs[m][0]
                u,v=Y[l],Y[m]
                add(c,partial,(center,N))
                if p==2:
                    add((c+v)/2,[(b,.5)]+[(k,.5*w) for k,w in partial],(rad+m,N))
                add(v,[(b,1.)])
                if p==2:
                    add((c+u)/2,[(a,.5)]+[(k,.5*w) for k,w in partial],(rad+l,N))
                    add((u+v)/2,[(a,.5),(b,.5)],edge(a,b,u,v))
                add(u,[(a,1.)])
                self.left.append(i);self.right.append(j)
                self.os.append((X[i],r))
        self.left=np.array(self.left);self.right=np.array(self.right)
        self.nt=len(self.left)
        self.Q=np.array(self.Q).reshape(self.nt,-1,3)
        self.E=sp.coo_matrix((W,(I,J)),shape=(self.Q.size,self.dof)).tocsr()
        self.C=sp.coo_matrix((np.tile([1.,-1.],self.nt),(np.stack((self.left,self.right),axis=1).ravel(),np.repeat(np.arange(self.nt),2))),shape=(self.n,self.nt)).tocsr()
        self.os=np.array(self.os)
        self.basis=np.array([np.diag([1,0,-1]),np.diag([0,1,-1]),[[0,1,0],[1,0,0],[0,0,0]],
                [[0,0,1],[0,0,0],[1,0,0]],[[0,0,0],[0,0,1],[0,1,0]]],float)
        assert p==1 or len(self.edges)==len(V)*2
    def evaluate(self,z,pr,q=5,order=2):
        # Current metric is Euclidean in physical coordinates. z and Q are in the initial frame.
        x,T=z
        P=(self.Q+(self.E@x).reshape(self.Q.shape))@T
        C=self.C; R=self.os@T
        D=self.nt;k=P.shape[1]
        q=2 if self.p==1 else q
        w,(l,r,s)=rule(self.p,q)
        pressure=C.T@pr
        N=0;Vol=np.zeros(self.n);Ga=[];Gb=[];H=[];M=[];G=np.zeros(5);Z=np.zeros((5,5))
        low=1e5
        costs=np.zeros(self.n)
        for c in range(0,D,320):
            sl=slice(c,c+320);Y=P[sl]
            A,V,*data=integrate(Y,self.p,q,pressure[sl],order)
            N+=A.sum()
            costs+=np.bincount(self.left[sl],A,minlength=self.n)+np.bincount(self.right[sl],A,minlength=self.n)
            a=r@Y;b=s@Y
            J0=np.cross(a,b); y=np.linalg.norm(J0,axis=2);normal=J0/y[:,:,None]
            for h,ids in enumerate([self.left[sl],self.right[sl]]):
                d=(1-2*h)*((l@Y)-R[sl,h,None,:])
                vol=np.einsum('tki,tki,k->t',d,J0,w)/3
                Vol+=np.bincount(ids,vol,minlength=self.n)
                low=min(low,np.min(np.sum(d*J0,axis=2)))
            if order==0:continue
            g,v,F=data
            Ga.append(g@T.T);Gb.append(v@T.T)
            H.append(np.einsum('ia,tmank,jk->tminj',T,F,T,optimize=True).reshape(len(Y),3*k,3*k))
            # Right multiplication of physical coordinates by exp(E), Tr E=0.
            U=np.einsum('tqi,kij->tqkj',normal,self.basis)
            u=np.einsum('tqki,tqi->tqk',U,normal)
            z0=y*w
            G-=np.einsum('tqk,tq->k',u,z0)
            Z+=2*np.einsum('tqki,tqji,tq->kj',U,U,z0,optimize=True)-np.einsum('tqk,tqj,tq->kj',u,u,z0,optimize=True)
            g=-2*U+u[:,:,:,None]*normal[:,:,None,:]
            M.append((np.einsum('qn,tqki,q->tnki',r,np.cross(b[:,:,None,:],g),w,optimize=True)+
                np.einsum('qn,tqki,q->tnki',s,np.cross(g,a[:,:,None,:]),w,optimize=True))@T.T)
        if not order:return 2*N/self.n,Vol,costs,float(low)
        Hp=sp.bsr_matrix((np.concatenate(H),np.arange(D),np.arange(D+1)))
        Gp=self.E.T@np.concatenate(Ga).ravel();Vd=sp.bsr_matrix((np.concatenate(Gb).reshape(D,1,3*k),np.arange(D),np.arange(D+1)))
        W=(C@(Vd@self.E)).tocsr()
        Hess=self.E.T@(Hp@self.E)
        MW=self.E.T@np.concatenate(M).transpose(0,1,3,2).reshape(-1,5)
        # First vertex fixed and pressure[0]=0 fix translations and the pressure gauge.
        A=sp.bmat([[Hess[3:,3:],MW[3:],-W[1:,3:].T],[MW[3:].T,Z,None],[-W[1:,3:],None,None]],format='csc')
        grad=np.r_[(Gp-W.T@pr)[3:],G,-(Vol-1)[1:]]
        return 2*N/self.n,Vol,float(low),A,grad
    def solve(self,verbose=False):
        p=np.zeros(self.n);z=np.zeros(self.dof),np.eye(3)
        for it in range(11):
            S,v,h,H,g=self.evaluate(z,p)
            err=float(np.max(abs(g)))
            if verbose:print('step',it,'A',S,'res',err,'det',h,flush=True)
            if h<1e-5:raise ArithmeticError('inverted or very short face')
            if err<1e-9:break
            step=sp.linalg.spsolve(H,-g,permc_spec='COLAMD')
            if not np.all(np.isfinite(step)) or max(abs(step))>1:raise ArithmeticError('oversized step')
            T=z[1]@scipy.linalg.expm(np.einsum('kij,k->ij',self.basis,step[self.dof-3:self.dof+2]))
            z=z[0]+np.r_[np.zeros(3),step[:self.dof-3]],T
            p[1:]+=step[self.dof+2:]
        if err>=1e-9:raise ArithmeticError('did not converge')
        S,v,c,h=self.evaluate(z,p,7,0)
        assert h>1e-5 and max(abs(v-1))<1e-8 and abs(S-c.mean())<1e-9 and abs(np.linalg.det(z[1])-1)<1e-9
        return dict(cost=float(S),residue=err,lowest_sample=h,volume_error=float(max(abs(v-1))),
            iterations=it,linear_strain=float(np.linalg.norm(z[1]-np.eye(3))),site_area=c.tolist(),T=z[1].tolist()),z,p

def trial(name,levels=(1,2),verbose=False):
    d={'word':name}
    start=time.time()
    try:
        X,L,V,F,Y=init(name)
        d.update(Y)
        d['types']=np.bincount([i for i,j,t,f in F]+[j for i,j,t,f in F],minlength=len(X)).tolist()
        if verbose:print(name,Y,flush=True)
        for p in levels:
            c=Chart(X,L,V,F,p)
            data,z,pr=c.solve(verbose)
            d['p%d'%p]=data
    except Exception as ex:
        if verbose:raise
        d['issue']=repr(ex)
    d['elapsed']=round(time.time()-start,3)
    return d
if __name__=='__main__':
    for name in sys.argv[1:]:
        d=trial(name,verbose=True)
        print(d['word'],d['N'],d['p1']['cost'],d['p2']['cost'],d['elapsed'],flush=True)
