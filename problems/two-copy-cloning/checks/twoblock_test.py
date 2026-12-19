"""Check both changes of variables and the endpoint term in the two-block formulation."""
from itertools import product
import numpy as np

rng = np.random.default_rng(710945)
t0 = 2/5.197042499290087
id4 = np.eye(4)
a,b,c,d = id4
basis = np.stack([a+b,a-b,c+d,c-d,a+c,a-c,b+d,b-d])/np.sqrt(2)
signs = np.rint(2*basis[:4]@basis[4:].T)
assert np.array_equal(signs, [[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])


def close(x,y):
    np.testing.assert_allclose(x,y,atol=2.e-10,rtol=1.e-10)


def norm(x):
    return np.sum(x*x)


def orth(n):
    return np.linalg.qr(rng.normal(size=(n,n)))[0]


def diag(x,y):
    return np.block([[x,np.zeros_like(y)],[np.zeros_like(x),y]])


def anti(x,y):
    return np.block([[np.zeros_like(y),x],[y,np.zeros_like(x)]])


def stack(T):
    return np.concatenate(T,axis=0)


def symmetric(x):
    return anti(x,x.T)


def check_records(Z,R):
    for w in (Z[:4],Z[4:]):
        for i,j in product(range(4),repeat=2):
            if i!=j:
                close(w[i]@w[j].T,0)
                close(w[i].T@w[j],0)
    close(stack(R)@stack(R).T,np.eye(4*len(R[0])))


def records(Z,L,R):
    check_records(Z,L)
    close(stack(R)@stack(R).T,np.eye(4*len(R[0])))
    v = np.stack(Z)
    n = norm(v)
    r = np.einsum('ij,iab,jab->',signs,v[:4],v[4:])
    T = np.stack([stack(L)@x@stack(R).T for x in Z])
    T = T.reshape(8,4,len(L[0]),4,len(R[0]))
    A = np.einsum('ia,iajbk->bjk',basis,T)
    B = np.einsum('ib,iajbk->ajk',basis,T)
    return np.array([n,r,norm(A)+norm(B),norm(A-B)])


def twin(X,U,R,check=True):
    A,B,C,D = R
    if check:
        close(U.T@U,np.eye(len(U)))
        close(X[0]@X[1],0)
        for x in X:
            close(x,x.T)
        close(stack(R).T@stack(R),np.eye(len(U)))
        close(stack(R)@stack(R).T,np.eye(len(U)))
    Y = [U.T@x@U for x in X]
    Z = [x@U for x in X]
    F = A@(X[0]+Y[0])+D@(X[1]+Y[1])+B@(Z[0]+Z[1].T)+C@(Z[1]+Z[0].T)
    proj = np.stack([F@r.T for r in R])
    dual = proj[[0,2,1,3]].swapaxes(1,2)
    n = norm(np.stack(X))+norm(np.stack(Y))
    r = sum(np.trace(x@y) for x,y in zip(X,Y))+2*np.trace(Z[0]@Z[1])
    slack = norm(proj-dual)
    for i in [0,1]:
        left = (A if not i else D)@X[i]+(C if not i else B)@Z[i].T
        right = (A if not i else D)@Y[i]+(B if not i else C)@Z[i]
        if not i:
            left0,right0 = left,right
        else:
            close(np.sum(left0*left),0)
            close(np.sum(right0*right),0)
            close(np.sum((left0+right0)*(left+right)),
                  -np.sum((left0-right0)*(left-right)))
            close(left0+right0+left+right,F)
    return np.array([n,r,norm(F),slack/2]),norm(proj-proj.swapaxes(1,2))


def forward(Z):
    # Symmetric dilation. A rectangular shape permits zero diagonal blocks
    # with different sizes.
    m,n = Z[0].shape
    L0 = np.eye(m).reshape(4,-1,m)
    R0 = np.eye(n).reshape(4,-1,n)
    E = [np.block([[np.zeros((m,m)),z],[z.T,np.zeros((n,n))]]) for z in Z]
    R = [np.block([[l,np.zeros((len(l),n))],[np.zeros((len(r),m)),r]])
         for l,r in zip(L0,R0)]
    a0,b0,c0,d0 = R
    close(records(E,R,R),2*records(Z,L0,R0))

    def letter(v):
        x,y,z,w = v
        h = x+y+z-w
        k = x-y+z+w
        q,J = np.linalg.eigh(h-k)
        S = np.eye(len(h))-2*J[:,abs(q)>1.e-8]@J[:,abs(q)>1.e-8].T
        close((x+y)@S,x-y)
        close((z-w)@S,z+w)
        return x+y,z-w,S

    x,y,S = letter(E[:4])
    u,v,T = letter(E[4:])
    X = [diag(x,u),diag(y,v)]
    U = anti(S,T)
    H = [diag(a0,a0),anti(c0,b0),anti(b0,c0),diag(d0,d0)]
    f,bad = twin(X,U,H)
    close(f,4*records(Z,L0,R0))
    return f,abs(bad-2*f[-1])


def reverse(X,U):
    Y = [U.T@x@U for x in X]
    Z = [x@U for x in X]
    A = [diag(x,y) for x,y in zip(X,Y)]
    B = [diag(y,x) for x,y in zip(X,Y)]
    C = [symmetric(z) for z in Z]
    D = [symmetric(z.T) for z in Z]
    def split(a,c):
        return [(a[0]+c[0])/2,(a[0]-c[0])/2,(c[1]+a[1])/2,(c[1]-a[1])/2]
    z = split(A,C)+split(B,D)
    rows = np.eye(len(U)).reshape(4,-1,len(U))
    a0,b0,c0,d0 = rows
    r = [diag(a0,a0),anti(c0,b0),anti(b0,c0),diag(d0,d0)]
    f,bad = twin(X,U,rows)
    close(records(z,r,r),2*f)
    return f,abs(bad-2*f[-1])


def test():
    changes = []
    for m,n in product([1,2,4],[1,3,5]):
        z = []
        for h in range(2):
            l,r = orth(4*m),orth(4*n)
            for i in range(4):
                z.append(l[:,i*m:(i+1)*m]@rng.normal(size=(m,n))@r[:,i*n:(i+1)*n].T)
        f,bad = forward(z)
        changes.append(bad)
        assert f[3]>1.e-4
    for m in [1,2,3,5]:
        for k in [0,1,2*m,4*m-1,4*m]:
            U,V = orth(4*m),orth(4*m)
            x = [p@np.diag(rng.normal(size=p.shape[1]))@p.T for p in [V[:,:k],V[:,k:]]]
            f,bad = reverse(x,U)
            changes.append(bad)
    assert min(changes)>1.e-6
    for t in [1/5,27/100,t0,39/100]:
        U = np.eye(4)[[2,0,1,3]]
        f,_ = reverse([np.diag([1.,1.,t,0.]),np.zeros((4,4))],U)
        close(f,[4+2*t*t,1+2*t,16,0])
        s = 2/t
        close(s*f[0]-4*f[1]-(s-1-t)*f[2]/4,0.)
    print('9 forward, 20 reverse, 4 equality cases.')
    print('Without the exchange, minimum discrepancy',min(changes))


if __name__=='__main__':
    test()
