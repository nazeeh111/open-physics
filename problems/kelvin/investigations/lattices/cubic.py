"""Cubic periodic sites, orbital symmetry and a power-diagram area gradient."""
from collections import Counter
import ctypes as ct
from functools import lru_cache
from itertools import product
from pathlib import Path
import numpy as np

_LIB=ct.CDLL(str(Path(__file__).with_name("poly.so").resolve()))
_calc=_LIB.compute
_calc.restype=ct.c_int
_calc.argtypes=[ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_double,ct.c_int,ct.c_void_p,ct.c_void_p]
eye=np.eye(3,dtype=int)
cyc=eye[[2,0,1]]
half=np.diag([1,-1,-1])
quart=np.array([[0,-1,0],[1,0,0],[0,0,1]])
mirror=eye[[1,0,2]]

@lru_cache(None)
def group(name):
    """Generators act by x -> M x + b/8, then reduce modulo the unit cube."""
    gens=[(cyc,[0,0,0])]
    if name[1:] in ("23","432","m3n","m3","43m"):
        gens.append((half,[0,0,0]))
    if name[1:] in ("213","a3"):
        gens.append((half,[4,4,0]))
    if name[1:] in ("a3","m3n","m3"):
        gens.append((-eye,[0,0,0]))
    if name[1:]=="m3n":
        gens.append((mirror,[4,4,4]))
    if name[1:]=="43m":
        gens.append((mirror,[0,0,0]))
    if name[1:]=="432":
        gens.append((quart,[0,0,0]))
    if name[1:]=="4332":
        gens.append((quart,[2,2,6]))
    if name[1:]=="4232":
        gens.append((quart,[4,4,4]))
    if name[0]=="I":
        gens.append((eye,[4,4,4]))
    if name[0]=="F":
        gens.append((eye,[0,4,4]))
    def key(m,b):
        return (*m.ravel(),*b)
    mats={key(eye,[0,0,0]):(eye,np.zeros(3,dtype=int))}
    queue=list(mats.values())
    for m,b in queue:
        for r,h in gens:
            a,d=r@m,(r@b+h)%8
            if key(a,d) not in mats:
                mats[key(a,d)]=(a,d)
                queue.append((a,d))
    m,b=map(np.array,zip(*queue))
    return m,b

def families(name):
    """Find distinct orbits of affine subtori through points on a 16^3 grid.
    Signed permutations imply each free coordinate is independent or equals
    another free coordinate up to sign and an additive constant.
    """
    M,t=group(name)
    grid=np.array(list(product(range(16),repeat=3)))
    U=(M[:,None,:,:]@grid[None,:,:,None])[...,0]+2*t[:,None,:]
    stab=np.all((U-grid)%16==0,axis=-1).T
    proj=stab.astype(int)@M.reshape(len(M),9)
    proj=proj.reshape(-1,3,3)
    types=set()
    seen=set()
    for x,A in zip(grid,proj):
        vec=[]
        for j,c in enumerate(A.T):
            if c.any() and not any(v[j] for v in vec):
                b=np.sign(c)
                assert b[j]==1
                vec.append(b)
        B=np.array(vec,dtype=int).reshape(-1,3).T
        def normalize(y,E):
            if E.shape[1]==0:
                return tuple(y%16)
            starts=np.argmax(abs(E),axis=0)
            H=E*E[starts,np.arange(len(starts))]
            y=(y-H@y[starts])%16
            return tuple([*y,*H[:,np.argsort(starts)].T.ravel()])
        code=normalize(x,B)
        if code in seen:
            continue
        choices=[normalize(m@x+2*h,m@B) for m,h in zip(M,t)]
        seen.update(choices)
        types.add(min(choices))
    return sorted(types,key=lambda t:(len(orbit(name,t)[0]),len(t),t))

@lru_cache(None)
def orbit(name,code):
    """(X,Z) for an orbit of positions X + Z@parameters, all fractional."""
    M,t=group(name)
    b=np.array(code[:3])
    E=np.array(code[3:]).reshape(-1,3).T
    X=(M@b+2*t)%16
    Z=M@E
    coords=np.column_stack((X,Z.reshape(len(M),-1)))
    _,idx=np.unique(coords,return_index=True,axis=0)
    return X[idx]/16,Z[idx]

class Sites:
    def __init__(self,orbits):
        mult=[len(X) for X,Z in orbits]
        self.counts=np.array(mult)
        self.n=int(sum(mult))
        self.a=self.n**(1/3)
        self.rep=np.ascontiguousarray(np.cumsum([0]+mult[:-1]),dtype=np.int32)
        self.labels=np.repeat(np.arange(len(mult)),mult)
        self.X=np.concatenate([X for X,Z in orbits])*self.a
        self.d=sum(Z.shape[2] for X,Z in orbits)
        self.J=np.zeros((self.n,3,self.d))
        i=j=0
        for X,Z in orbits:
            k,l=i+len(X),j+Z.shape[2]
            self.J[i:k,:,j:l]=Z*self.a
            i,j=k,l
        self.solver_calls=0
    def pos(self,u):
        return self.X+self.J@u
    def eval(self,X,h):
        X=np.ascontiguousarray(X,dtype=float)
        weights=np.ascontiguousarray(h[self.labels],dtype=float)
        out=np.empty((len(h),2,4*self.n+1))
        assert X.shape==(self.n,3) and len(h)==len(self.rep)
        ret=_calc(self.n,X.ctypes.data,weights.ctypes.data,self.a,len(h),
                  self.rep.ctypes.data,out.ctypes.data)
        self.solver_calls+=1
        if ret:
            raise ArithmeticError('poly.cpp returned '+str(ret))
        return out[:,:,0],out[:,:,1:].reshape(len(h),2,self.n,4)
    def solve(self,u):
        X=self.pos(u)
        h=np.zeros(len(self.rep))
        for it in range(15):
            Y,G=self.eval(X,h)
            V,A=Y.T
            diff=V-1.
            W=np.add.reduceat(G[:,:,:,3],self.rep,axis=2)
            if np.max(abs(diff))<1e-11:break
            h[1:]-=np.linalg.solve(W[1:,0,1:],diff[1:])
        if np.max(abs(diff))>=1e-10:raise ArithmeticError('power Newton failed')
        # One power weight is fixed. Eliminate the others by the adjoint.
        dX=G[:,:,:,:3].reshape(len(h),2,-1)@self.J.reshape(3*self.n,self.d)
        cost=self.counts/self.n
        adj=np.linalg.solve(W[1:,0,1:].T,cost@W[:,1,1:])
        grad=cost@dX[:,1]-adj@dX[1:,0]
        return float(cost@A),grad,h
    def objective(self,u):
        try:
            return self.solve(u)[:2]
        except (ArithmeticError,np.linalg.LinAlgError):
            return 1e4, np.zeros_like(u)
    def closest(self,u):
        X=self.pos(u)
        y=X[:,None]-X[self.rep]
        y-=self.a*np.rint(y/self.a)
        ds=np.sum(y*y,axis=2)
        ds[self.rep,np.arange(len(self.rep))]=self.a**2
        return float(np.sqrt(ds.min()))

def controls():
    from geometry import S
    def fixed(X):
        return (np.array(X,dtype=float),np.empty((len(X),3,0)))
    fcc=(np.ones((3,3))-np.eye(3))*.5
    centering=np.vstack((np.zeros(3),fcc))
    A=(centering[:,None,:]+np.array([1.,-1.])[None,:,None]/8).reshape(-1,3)
    B=(centering[:,None,:]+.5+centering[None,:,:]*.5).reshape(-1,3)
    return dict(A15=Sites([fixed(S[:2]/2),fixed(S[2:]/2)]),
                BCC=Sites([fixed([[0,0,0],[.5,.5,.5]])]),
                C15=Sites([fixed(A),fixed(B)]))

def numerical_checks():
    from stacks import equal
    for name,L in controls().items():
        value,g,h=L.solve([])
        X=L.X%L.a
        Y,k=equal(X,np.eye(3)*L.a)
        print(name,value,h,Counter(len(row[3]) for row in Y))
        assert abs(value-np.mean([row[1] for row in Y]))<1e-10
        assert np.max(abs(h[L.labels]-k))<1e-9
    rng=np.random.default_rng(4751)
    for name,L in controls().items():
        dX=rng.normal(size=L.X.shape)*.025
        s=Sites([(x[None],d[None,:,None]) for x,d in zip(L.X/L.a,dX)])
        u=np.ones(s.n)
        a,g,h=s.solve(u)
        step=2e-6
        slope=(s.solve(u+step)[0]-s.solve(u-step)[0])/(2*step)
        assert abs(g.sum()-slope)<1e-7,(g.sum(),slope)
        print('slope',name,g.sum(),slope)
if __name__=="__main__":
    numerical_checks()
    for name in ("P213","P23","P4332","I4332","I23","Pm3n","Pa3","P432","P4232"):
        f=families(name)
        print(name,len(group(name)[0]),'orbit: sites, dofs, code')
        for code in f:
            print(len(orbit(name,code)[0]),len(code)//3-1,''.join('%x'%x for x in code[:3]),*map(int,code[3:]))
