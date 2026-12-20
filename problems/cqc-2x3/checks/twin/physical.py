"""Independent numerical consistency tests. Only the analytic and integer arguments certify theorems."""
import math
import numpy as np
rng=np.random.default_rng(199812)
def adj(x):return x.conj().T
def pair(x,y):return np.trace(x@y).real
def h(x):
    return math.atanh(x)/x if x else 1.
def g(x):
    return .5*((1+x)*math.log1p(x)+(1-x)*math.log1p(-x))
def ent(p):
    return -sum(x*math.log(x) for x in p.flat if x>0)
def entropy(A):
    return ent(np.linalg.eigvalsh(A))
def gen(k,l):
    return rng.normal(size=(k,l))+1j*rng.normal(size=(k,l))
S=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
eye=np.eye(2)
F=np.exp(2j*math.pi/3*np.outer(range(3),range(3)))/math.sqrt(3)
def logmetric(A,B,T):
    a,U=np.linalg.eigh(A)
    b,V=np.linalg.eigh(B)
    d=np.abs(adj(U)@T@V)**2
    return sum(d[i,j]*(math.log(a[i]/b[j])/(a[i]-b[j])
        if abs(a[i]-b[j])>1.e-9 else 2/(a[i]+b[j])) for i in range(2) for j in range(2))
def plane(j):
    if j<2:return np.eye(3,dtype=complex)[:,:2] if j==0 else F[:,:2]
    if j<5:return np.linalg.qr(np.column_stack([np.eye(3)[0],F[:,0]]))[0]
    return np.linalg.qr(gen(3,2))[0]

def check(j,w):
    t0=np.diag([.5*(1+w),.5*(1-w)])
    T=np.array([0.,0.,w])
    s=math.sqrt(1-w*w)
    V=plane(j)
    Q,R=adj(V),adj(V)@F
    r=gen(4,4)
    r=r@adj(r)
    r/=np.trace(r)
    D=r[:2,:2]-r[2:,2:]
    W=2*r[:2,2:]
    tau=r[:2,:2]+r[2:,2:]
    # Normalize on Bob and apply a nonsingular change of prior.
    d,U=np.linalg.eigh(tau)
    A=np.sqrt(t0)@U@np.diag(1/np.sqrt(d))@adj(U)
    A=np.kron(eye,A)
    r=A@r@adj(A)
    x=rng.uniform(.08,.54)
    z=rng.uniform(.3,.77)
    if x*x+z*z>.85:z=.65
    target=(eye+x*S[0]+z*S[2]+.09*S[1])/2
    r=.18*r+.82*np.kron(target,t0)
    if j==0:r=np.kron(target,t0)
    D=r[:2,:2]-r[2:,2:]
    W=2*r[:2,2:]
    L=(W+adj(W))/2
    z=np.trace(D).real
    x=np.trace(L).real
    y=np.trace(W).imag
    tau=r[:2,:2]+r[2:,2:]
    assert np.max(np.abs(tau-t0))<1.e-10
    b=np.array([pair(D-z*t0,k) for k in S])/[1,1,s]
    a=np.array([pair(L-x*t0,k) for k in S])/[1,1,s]
    B=np.linalg.norm(b)
    O=np.array([eye,S[0],S[1],(S[2]-w*eye)/s])
    Z0=np.array([[pair(D,(i@j+j@i)/2) for j in O] for i in O])
    vals,vec=np.linalg.eigh(Z0)
    direct=np.dot((vec.T@np.r_[x,a])**2,[h(v) for v in vals])
    G=np.diag([h(w),h(w),1])
    metric=logmetric(t0,t0,D)-z*z
    assert abs(metric-b@G@b)<5.e-9
    if j==0:
        assert np.max(np.abs(Z0-z*np.eye(4)))<1.e-12
        assert abs(direct-x*x*h(z))<1.e-10
        return
    d=b/B
    t=B/s
    v=T@d
    e=np.r_[s,-T]
    q=np.r_[0,d]
    assert np.max(np.abs(Z0-z*np.eye(4)-t*(np.outer(e,q)+np.outer(q,e))))<1.e-10
    plus=z+t*(1-v)
    minus=z-t*(1+v)
    assert np.max(np.abs(vals-np.array([minus,z,z,plus])))<1.e-9
    t1=np.diag(1/np.sqrt(np.diag(t0)))
    assert np.max(np.abs(np.linalg.eigvalsh(t1@D@t1)-[minus,plus]))<1.e-10
    M=(h(plus)-h(z))/(plus-z)
    N=(h(z)-h(minus))/(z-minus)
    u=a/(x*B)
    K=(M-N)/(2*t)
    J=(M+N)/2
    y0=1-t*T@u
    y1=d@u
    calc=h(z)*(u@u)+K*(y0*y0+t*t*y1*y1)+2*J*y0*y1
    assert abs(direct-x*x*(h(z)+B*B*calc))<5.e-9
    def data(M):
        idx=np.sum(np.abs(M)**2,axis=0)>1.e-19
        mat=M[:,idx]
        p=np.real(np.diag(adj(mat)@t0@mat))
        coord=lambda L:np.real(np.diag(adj(mat)@L@mat))/p
        rd=np.array([coord(sig*.5) for sig in (S[0],S[1],s*S[2])])
        C=(rd*p)@rd.T
        assert np.max(np.abs(coord(D)-z-b@rd))<2.e-10
        assert np.max(np.abs(coord(L)-x-a@rd))<2.e-10
        assert abs(np.trace(C)-1)<1.e-8
        return p,C,coord(L),coord(D)
    pq,CQ,uq,vq=data(Q)
    pr,CR,ur,vr=data(R)
    mi=lambda p,v:sum(a1*g(b1) for a1,b1 in zip(p,v))-g(p@v)
    A0=np.array([[1+z,x+1j*y],[x-1j*y,1-z]])*.5
    gap=entropy(A0)+entropy(t0)-entropy(r)-mi(pr,ur)-mi(pq,vq)
    truechi=entropy(t0)+ent(np.array([(1+z)/2,(1-z)/2]))-sum(entropy((t0+h0*D)/2) for h0 in [1,-1])
    dz=(b@G@b-b@CQ@b)/(1-max(0,minus)**2)
    assert 2*(truechi-mi(pq,vq))>=dz-1.e-8
    full=logmetric(t0+D,t0-D,W)
    assert full>=direct+y*y*h(z)-1.e-8
    R0=lambda xx,zz:2*(g(math.hypot(xx,zz))-g(xx)-g(zz))-.79*xx*xx*(h(zz)-1)
    diff=sum(p*R0(m,n) for p,m,n in zip(pr,ur,vr))-R0(x,z)
    low=dz+.79*(direct-x*x*h(z)-a@CR@a)+diff
    assert 2*gap>=low-1.e-8
    assert diff>=-(.053+.182*x*x)*(b@CR@b)-1.e-9
    if x<=.34 and z>=.2:
        gamma=(.34 if z<=.5 else .5)/(1-z*z)
        assert diff>=-gamma*x*x*(b@CR@b)+.42*x*(h(z)-1)/z*(b@CR@a)-1.e-9

if __name__=='__main__':
    for w in (0.,.04,.295,.4):
        for i in range(80):
            check(i,w)
        print('direct checks, w =',w,flush=True)
