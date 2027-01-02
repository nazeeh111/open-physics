"""Numerical checks of the logarithmic mixing argument with a time-dependent bath.

Run from the project root with ./run experiments/mixing.py.
Only finite matrices are used. These tests do not estimate asymptotic rates.
"""
import numpy as np
from scipy.linalg import expm


rng=np.random.default_rng(519147)
def random(n):
    return rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))


def dagger(z):
    return z.conj().T


def weighted(z,p,w):
    a=p**(.5/w)
    return np.linalg.norm(np.linalg.svd(a[:,None]*z*a[None,:],compute_uv=False),ord=w)


def basis(p):
    n=len(p)
    b=[np.eye(n)]
    for i in range(n-1):
        a=np.zeros((n,n))
        a[i,i]=1
        for e in b:a-=np.dot(np.diag(a)*np.diag(e),p)*e
        b.append(a/weighted(a,p,2))
    for i in range(n):
        for j in range(n):
            if i==j:continue
            a=np.zeros((n,n))
            a[i,j]=(p[i]*p[j])**(-.25)
            b.append(a)
    return b


def observable(jumps,H,X):
    y=1j*(H@X-X@H)
    for m in jumps:
        r=dagger(m)@m
        y+=dagger(m)@X@m-.5*(r@X+X@r)
    return y


def model(i):
    # Physical coupling is the conjugate of two unequal one-site fields.
    # All calculations are in energy coordinates with transformed site flips.
    u=np.linalg.qr(random(4))[0]
    scales=np.array([.28+i*.005,.47+i*.007])
    level=np.array([0,1])
    gaps=np.add.outer(scales[0]*level,scales[1]*level).reshape(-1)
    marg=[np.exp(-a*level) for a in scales]
    marg=[p/p.sum() for p in marg]
    p=np.kron(*marg)
    dbasis=np.array([np.kron(a,b) for a in basis(marg[0]) for b in basis(marg[1])])
    energy=np.array([(a!=0)+(b!=0) for a in range(4) for b in range(4)])
    weight=np.sqrt(p[:,None]*p[None,:])
    vectors=lambda z:np.einsum('aij,ij,ij->a',dbasis.conj(),weight,z)
    matrix=lambda z:np.einsum('a,aij->ij',z,dbasis)
    norm=lambda z:np.sqrt(np.sum(weight*np.abs(z)**2))
    gram=np.stack([vectors(a) for a in dbasis],axis=1)
    assert np.linalg.norm(gram-np.eye(16))<1e-12
    J=[]
    d2=np.eye(2)
    axes=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
    diffs=np.round(np.subtract.outer(gaps,gaps),9)
    for i in range(2):
        for A in axes:
            X=dagger(u)@np.kron(A if i==0 else d2,A if i==1 else d2)@u/np.sqrt(2)
            for x in np.unique(diffs):
                J.append(X*(diffs==x)*np.exp(-max(0,x)/2))
    g=lambda jumps,H: np.stack([vectors(observable(jumps,H,a)) for a in dbasis],axis=1)
    gen=g(J,np.zeros((4,4)))
    assert np.linalg.norm(gen-dagger(gen))<1e-11
    mats=[]
    for order in [[0,1,3,2],[1,0,2,3],[2,3,0,1]]:
        added=[]
        for j,k in zip(order,order[1:]+order[:1]):
            m=np.zeros((4,4))
            m[k,j]=np.sqrt(.08/p[j])
            added.append(m)
        full=gen+g(added,np.diag(rng.normal(size=4)))
        assert np.linalg.norm(full[:,0])+np.linalg.norm(full[0,:])<2e-11
        assert np.linalg.norm(full-dagger(full))>.05
        mats.append(full[1:,1:])
    r=energy[1:]**(-.5)
    c=min(np.linalg.eigvalsh(-.5*r[:,None]*(a+dagger(a))*r[None,:]).min() for a in mats)
    assert c>0
    times=[.11,.29,.07]
    T=np.eye(15)
    for t,a in zip(times,mats):
        T=T@expm(t*a)
    s=np.linalg.svd(T,compute_uv=False)
    e=np.sort(energy[1:])
    assert np.all(np.log(s).cumsum()<=-sum(times)*c*e.cumsum()+1e-10)
    assert np.all(s<=np.exp(-sum(times)*c*e[np.arange(15)//2]/2)+1e-10)
    bound=2*((1+3*np.exp(-sum(times)*c/2))**2-1)
    assert s.sum()<=bound
    h=np.log(8/np.sqrt(min(p.min() for p in marg)))
    maxratio=0
    for j in range(24):
        x=random(4)*(.02 if j%2 else 1)+(np.eye(4) if j%2 else 0)
        a=vectors(x)
        y=matrix(a*np.exp(-h*energy))
        ratio=weighted(y,p,4)/weighted(x,p,2)
        maxratio=max(maxratio,ratio)
        assert ratio<=1+1e-11
        rho=x@dagger(x)
        rho/=np.trace(rho).real
        z=rho/weight
        a=vectors(z)
        y=matrix(a*np.exp(-h*energy))
        s2=weighted(y,p,2)
        y2=weighted(z,p,2)
        rate=np.dot(np.abs(a)**2,energy)
        assert y2*np.exp(-h*rate/y2**2)<=s2+1e-11
        assert s2<=weighted(z,p,4/3)+1e-11<=np.sqrt(y2)+2e-11
        assert abs(norm(z)-y2)<1e-12
    return c,maxratio,s.sum()/bound


if __name__=='__main__':
    vals=np.array([model(i) for i in range(16)])
    print('Sixteen rotated models with three nonreversible intervals each.')
    print('Smallest comparison constant, largest contraction ratio, largest trace-ideal ratio')
    print(vals[:,0].min(),vals[:,1].max(),vals[:,2].max())
