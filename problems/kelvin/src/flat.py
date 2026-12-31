"""Analytic jet assembly in site-slope and local-intercept coordinates."""
from geometry import *
def crossmat(r):
    a,b,c=r
    return np.array([[0,-c,b],[c,0,-a],[-b,a,0]])
def cell_der(i):
    c=cell(i)
    V=c.vertices; U=vertex_map(c); n=U.shape[-1]
    a=v=0.; da=np.zeros(n);dv=np.zeros(n)
    ha=np.zeros((n,n));hv=np.zeros((n,n))
    av=np.zeros_like(V);gv=np.zeros_like(V)
    for j,F in enumerate(c.faces,1):
        d=c.offsets[j]; l=np.linalg.norm(d); m=d/l
        r=V[F[0]];u=U[F[0]]
        A=0.
        for p,q in zip(F[1:-1],F[2:]):
            s,t=V[p],V[q]; w,z=U[p],U[q]
            A+=m@np.cross(s-r,t-r)*.5
            v+=r@np.cross(s,t)/6
            ha-=(w-u).T@crossmat(m)@(z-u)*.5
            hv-=(u.T@crossmat(t)@w+w.T@crossmat(r)@z+z.T@crossmat(s)@u)/6
            for b,x,y in [(F[0],s,t),(p,t,r),(q,r,s)]:
                av[b]+=np.cross(x-y,m)*.5
                gv[b]+=np.cross(x,y)/6
        a+=A
        # curvature of the vector-area norm, since all polygon vectors remain parallel to d
        M=np.zeros((3,n));M[:,:3]=-np.eye(3);M[:,4*j:4*j+3]=np.eye(3)
        ha+=.5*A/l**2*M.T@(np.eye(3)-np.outer(m,m))@M
    for k,tri in enumerate(c.triples):
        da+=av[k]@U[k]; dv+=gv[k]@U[k]
        for g,H in [(av,ha),(gv,hv)]:
            b=np.linalg.solve(c.offsets[tri].T,g[k])
            H[:3]+=b.sum()*U[k]
            for z,j in zip(b,tri): H[4*j:4*j+3]-=z*U[k]
    return a,v,da,dv,ha+ha.T,hv+hv.T
def weights():
    Y=[cell_der(i) for i in range(len(S))]
    G=np.zeros((8,32)); g=np.zeros(32)
    for i,(a,v,da,dv,*_) in enumerate(Y):
        for j,k in enumerate(cell(i).indices):
            g[4*k:4*k+4]+=da[4*j:4*j+4]
            G[i,4*k:4*k+4]+=dv[4*j:4*j+4]
    P=(g[3]/G[:2,3].sum())*np.r_[1.,1.,np.zeros(6)]
    assert abs(g-P@G).max()<1e-12 and abs(np.array([y[1] for y in Y])-1).max()<1e-13
    return P,Y
def local(penalty=0.,scale=1.):
    P,Y=weights()
    H=[];B=[]
    for i,(_,_,da,dv,ha,hv) in enumerate(Y):
        b=np.tile([1,1,1,scale],len(dv)//4)
        H.append((ha-P[i]*hv+penalty*np.outer(dv,dv))*np.outer(b,b))
        B.append(dv*b)
    return H,B
def symbol(q,H,B):
    h=np.zeros((32,32),complex); b=np.zeros((8,32),complex)
    for i in range(8):
        c=cell(i)
        T=(np.eye(8)[c.indices]*np.exp(1j*c.shifts@q)[:,None])
        D=np.kron(T,np.eye(4))
        h+=D.conj().T@H[i]@D
        b[i]=B[i]@D
    return h,b
def reduced(q,H,B):
    h,b=symbol(q,H,B)
    sites=np.delete(np.arange(32),np.arange(3,32,4))
    T=np.eye(32,dtype=complex)[:,sites]
    T[3::4]=-np.linalg.pinv(b[:,3::4],rcond=1e-12)@b[:,sites]
    return T.conj().T@h@T/8
def jets(i,degree=1):
    c=cell(i);r=c.offsets
    K=np.zeros((len(r),4,7+int(degree>1)))
    K[:,:,:4]=np.eye(4)
    K[:,3,4:7]=r
    if degree>1:
        K[:,:3,7]=r
        K[:,3,7]=((r*r).sum(axis=1)+W[c.indices])*.5
    return K.reshape(-1,K.shape[-1])
if __name__=='__main__':
    p,y=weights()
    print('S, pressure',np.mean([x[0] for x in y]),p)
    H,B=local()
    for q in [[0,0,0],[1,0,0],[1,1,0],[1,1,1],[.5,0,0],[.1,0,0],[.01,0,0],[.3,.2,.1]]:
        print(q,np.linalg.eigvalsh(reduced(np.pi*np.array(q),H,B))[:7])
    for k in [0,1,2,4,8,16,32]:
        H,B=local(k)
        for q in [[0,0,0],[1,0,0],[1,1,0],[1,1,1],[.5,0,0],[.1,0,0],[.3,.2,.1]]:
            print(k,q,np.linalg.eigvalsh(symbol(np.pi*np.array(q),H,B)[0])[:5])
