"""Crossed support identity on explicit ordered real records and Bell tensors.
Use Python 3 and NumPy. This numerical regression complements the exact check.
"""
import itertools
import numpy as np

I = np.eye(4)
C = np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
F = C / 2
bits = range(2)
pairs = list(itertools.product(bits,repeat=2))
rng = np.random.default_rng(278134)


def inner(a,b):
    return np.sum(a*b)


def sq(a):
    return inner(a,a)


def near(x,y):
    err = np.max(np.abs(np.asarray(x)-y))
    if err > 3e-10 or not np.isfinite(err):
        raise ArithmeticError((err,x,y))


def nonnegative(x):
    if not x >= -2e-10:
        raise ArithmeticError(x)


def projections(basis,d):
    return [np.kron(np.outer(i,i),np.eye(d)) for i in basis.T]


def records(basis,d,k,theta=None):
    # Protected ranges need not respect any other label's direction.
    Q = np.kron(basis,np.eye(d))
    W = [list(Q[:,i*d:(i+1)*d-1].T) for i in range(4)]
    order = rng.permutation(4)
    for i,j,a,b in [order,np.roll(order,2)]:
        B = Q[:,[(i+1)*d-1,(j+1)*d-1]]
        u,v = (B @ np.linalg.qr(rng.normal(size=(2,2)))[0]).T
        W[a].append(u)
        W[b].append(v)
    right = np.linalg.qr(rng.normal(size=(4*k,4*k)))[0]
    arr = []
    P,Q = [],[]
    if theta is not None:
        a = rng.normal(size=(4*d,4*d))
        a = (a-a.T)*theta
        o = np.linalg.solve(np.eye(4*d)-a,np.eye(4*d)+a)
    for i,u in enumerate(W):
        U = np.stack(u,axis=1)
        V = right[:,i*k:(i+1)*k]
        if theta is not None:
            U = o @ U
            P.append(U @ U.T)
            Q.append(V @ V.T)
        arr.append(U @ rng.normal(size=(d,k)) @ V.T)
    if theta is not None:
        return np.array(arr)/np.linalg.norm(arr), np.array(P), np.array(Q)
    return np.array(arr) / np.linalg.norm(arr)


def bench(t):
    a,b,c,g = I
    E = np.stack([a+b,a-b,c+g,c-g],axis=1)/np.sqrt(2)
    B = E @ F
    f = E.T @ c
    h = E.T @ b
    x = np.array(projections(I,1))
    y = np.array(projections(F,1))
    x[0] += t*np.outer(f,f)
    y[0] += t*np.outer(h,h)
    x[2:] = y[2:] = 0
    near(B[:,0],(a+c)/np.sqrt(2))
    return x,y


def split(basis,x,protected=True):
    d,k = (n//4 for n in x.shape[1:])
    el,er = projections(basis,d),projections(basis,k)
    for i,j in itertools.permutations(range(4),2):
        near(x[i].T @ x[j],0.)
        near(x[i] @ x[j].T,0.)
        if protected:
            near(x[i].T @ el[i] @ x[j],0.)
    y = np.array([[[((np.eye(4*d)-p if a else p) @ z @
                     (np.eye(4*k)-q if b else q)) for z,p,q in zip(x,el,er)]
                   for b in bits] for a in bits])
    near(y.sum(axis=(0,1)),x)
    def left(z):
        return np.einsum('ai,iadbk->bdk',basis,z.reshape(4,4,d,4,k))
    def right(z):
        return np.einsum('bi,iadbk->adk',basis,z.reshape(4,4,d,4,k))
    near(left(y[0,0]),right(y[0,0]))
    return y,np.stack([left(y[0,0]),left(y[0,1]),right(y[1,0])])


def test(X,Y,s,ideal=False):
    d,k = (n//4 for n in X.shape[1:])
    XX,Z = split(I,X)
    YY,R = split(F,Y.transpose(0,2,1))
    YY = YY.transpose(0,1,2,4,3)
    R = R.transpose(0,1,3,2)
    # Check unprotected directions can violate support invariance.
    if not ideal:
        for data,base in [(X,I),(Y.transpose(0,2,1),F)]:
            pr = projections(base,data.shape[2]//4)
            if max(np.linalg.norm(data[i] @ pr[i] @ data[j].T)
                   for i,j in itertools.permutations(range(4),2)) < 1e-9:
                raise ArithmeticError("unprotected supports accidentally invariant")
    n,p,h,z = ((sq(XX[a,b])+sq(YY[a,b]))/2 for a,b in pairs)
    K = np.einsum('ij,acikl,bdjkl->abcd',C,XX,YY)
    K = (K + K.transpose(1,0,3,2))/2
    U,V,T = Z
    W,B,D = R
    v = (sq(V)+sq(B))/2
    w = (inner(V,T)+inner(B,D))/2
    b1,b2 = inner(V,B),inner(T,D)
    G = np.array([[n,(p-v)/2,0],[(p-v)/2,v,w],[0,w,h]])
    H = np.array([[2*K[0,0,0,0],2*K[0,0,1,0],2*K[0,1,0,0]],
                  [2*K[0,0,1,0],b1,2*K[0,1,1,0]],
                  [2*K[0,1,0,0],2*K[0,1,1,0],b2]])
    for sg in (1,-1):
        Q = (Z+sg*R).reshape(3,-1)
        near(G+sg*H,Q@Q.T/2)
    # Direct mixed vectors and contractions, using the referee axis.
    X0 = X.reshape(4,4,d,4,k)
    Y0 = np.einsum('ij,jpxqy->ipxqy',F,Y.reshape(4,4,d,4,k))
    mixed = X0+Y0
    a = np.einsum('iixqy->qxy',mixed)
    b = np.einsum('ipxiy->pxy',mixed)
    near(a,U+V+W+D)
    near(b,U+T+W+B)
    near((sq(a)+sq(b))/2,2*n+p+h+4*K[0,:,:,0].sum())
    near(sq(a-b),2*(v+h-2*w-b1-b2+4*K[0,1,1,0]))
    mass = sq(X0)+sq(Y0)
    near(mass,2*(n+p+h+z))
    near(2*inner(X0,Y0),K.sum())
    t = 2/s
    cost = (s-2)*(s+1)/(2*s)
    e = 1+8/cost
    game_p = (4+s)/(2*(8+s+e))
    game_q = .5-game_p
    target = (4+s)*game_q/4
    # Minimize both endpoints then recompute directly from the Bell insertions.
    A0 = 2*(e*a+b)/(e*e-1)
    B0 = 2*(e*b+a)/(e*e-1)
    AL = np.einsum('ip,qxy->ipxqy',I/2,A0)
    BR = np.einsum('iq,pxy->ipxqy',I/2,B0)
    denominator = (sq(A0)+sq(B0))/game_p+mass/game_q
    numerator = sq(mixed+AL+BR)
    lhs = 4*(target*denominator-numerator)
    near(lhs,s*mass-4*K.sum()-cost/2*(sq(a)+sq(b))+cost/(2*(e+1))*sq(a-b))
    if ideal:
        near(lhs,0.)
        near(numerator/denominator,target)
    x = 2*t
    xi = -1/20
    cells = np.array([[[[x,x],[x,2]],[[x,2],[xi,2]]],
                      [[[x,xi],[2,2]],[[2,2],[2,2]]]])
    dc = 2*(x*n+2*p+2*h+s*z)-2*inner(cells,K)
    rho = (s-2)*(s-3)/(3*s)
    kap = 3/20
    u = (s-2)*(s+3)/s
    b0 = (s-2)*(s+5)/(2*s)
    y = (s-2)*(5*s+9)/(12*s)
    z0 = (s-2)*(3*s-1)/(4*s)
    q = (2+cost-xi)/2
    neg = np.array([[u,b0,b0],[b0,y+2*kap,q-2*kap],[b0,q-2*kap,z0+2*kap]])
    pos = np.array([[y,-q],[-q,z0]])
    terms = [dc,inner(neg,G-H),inner(pos,(G+H)[1:,1:]),
             rho*(3*p-v),(cost/(2*(e+1))-kap)*sq(a-b)]
    for term in terms:
        nonnegative(term)
    near(lhs,sum(terms))
    nonnegative(lhs-(sq(U-W)/2+3*p+v+2*h)/200)
    return abs(p-v),abs(lhs-sum(terms))


def main():
    s0 = 5.197042499290087
    near(s0**3-2*s0**2-17*s0+2,0)
    out = []
    for s in (103/20,s0,6.,9.):
        test(*bench(2/s),s,True)
        for d,k in [(1,1),(2,3),(3,2),(4,4)]:
            for _ in range(8):
                x = records(I,d,k)
                y = records(F,k,d).transpose(0,2,1)
                out.append(test(x,y,s))
    interference,residual = np.max(out,axis=0)
    if interference < 1e-3:
        raise ArithmeticError("missing interference after the split")
    print("Four exact-score examples and",len(out),"crossed records passed.")
    print("Largest interference and identity residual",interference,residual)


def raw(X,Y,P,Ph,Q,Qh,s):
    """One orientation of the cell comparison on arbitrary supports."""
    d,k = (n//4 for n in X.shape[1:])
    xx,Z = split(I,X,False)
    yy,R = split(F,Y.transpose(0,2,1),False)
    yy = yy.transpose(1,0,2,4,3)
    R = R.transpose(0,1,3,2)
    El = np.array(projections(I,d))
    Er = np.array(projections(I,k))
    Fl = np.array(projections(F,d))
    Fr = np.array(projections(F,k))
    Id,Ik = np.eye(4*d),np.eye(4*k)
    xi = -1/20
    x = 4/s
    t = 2/s
    M = np.array([[[x,x],[x,2]],[[2,2],[2,s]]])
    W = np.array([[[[x,x],[x,2]],[[x,2],[xi,2]]],
                  [[[x,xi],[2,2]],[[2,2],[2,2]]]])
    A,B,L,J = xx[0,0],yy[0,0],xx[1,1],yy[1,1]
    u = (Id-P) @ El @ X
    v = Y @ Fr @ (Ik-Q)
    dx,dy = sq(u),sq(v)
    hx = sq(xx[0,1])+sq(xx[1,0])
    hy = sq(yy[0,1])+sq(yy[1,0])
    near(u@Ph,u)
    near(Qh@v,v)
    delta = dx+dy
    eta = hx+hy
    nonnegative(eta-delta)
    DG = eta+sq(Z[0]-R[0])
    K = np.einsum('ij,acikl,dbjkl->abcd',C,xx,yy)
    def vals(a):
        i,j = a
        return (sq(xx[i,j])+sq(yy[j,i]))/2
    n,p,h,z = map(vals,pairs)
    d0 = 2*(x*n+2*p+2*h+s*z)-2*inner(K,W)
    dhat = np.zeros((2,2))
    for a,b in pairs:
        F1 = Fr if b == 0 else Ik-Fr
        E1 = El if a == 0 else Id-El
        l = xx[a,:, :,None] @ Q @ F1
        r = C[None,:,:,None,None]*((E1@P)[:,None] @ yy[:,b,None])
        form = lambda z,w,m: np.einsum('uijkl,vijkl,uv->',z,w,m)
        dhat[a,b] = form(l,l,M[a])+form(r,r,M[b])-2*form(l,r,W[a,b])
        nonnegative(dhat[a,b])
    error = np.einsum('ij,acikl,dbjkl,abcd->',C,
                       np.array([[u@Er,u@(Ik-Er)],[-u@Er,-u@(Ik-Er)]]),yy,W)
    yerr = np.einsum('ij,acikl,dbjkl,abcd->',C,xx,
                      np.array([[Fl@v,-Fl@v],[(Id-Fl)@v,-(Id-Fl)@v]]),W)
    zerr = np.einsum('ij,acikl,dbjkl,abcd->',C,
                     np.array([[u@Er,u@(Ik-Er)],[-u@Er,-u@(Ik-Er)]]),
                     np.array([[Fl@v,-Fl@v],[(Id-Fl)@v,-(Id-Fl)@v]]),W)
    dc = np.sum(dhat)
    near(d0-dc,-2*(error+yerr-zerr))
    nonnegative(1.8*delta-abs(zerr))
    S = np.einsum('ij,jab->iab',C,B)
    main = inner(u@(Ik-Er),S)
    nonnegative(5.2*np.sqrt(dx*hy)-abs(error-(x-2)*main))
    matched = (Id-P) @ A
    cost0 = sq(matched)
    near(inner(u,A+L/t),cost0-(dx-cost0)/t)
    Us = np.einsum('iadbk,bi->iadk',A.reshape(4,4,d,4,k),I).reshape(4,4*d,k)
    G = np.sum((Id-P)@Us,axis=0)
    near(inner(G,Z[0].reshape(4*d,k)),(cost0+sq(G))/2)
    near(main,inner(u,S@Ph)-inner(G,R[0].reshape(4*d,k))/2)
    Mij = np.einsum('ij,lj,jab->ilab',C,C,Q@(Ik-Fr)@Q)
    U = np.einsum('lba,ilac->ibc',A,Mij)
    side = S@Ph-A-L/t + U@Ph@Er
    Fwd = A[:,None]@Q@(Ik-Fr)-C[:,:,None,None]*(P[:,None]@J)/t
    nonnegative((64/9)*dc-sq(Fwd))
    nonnegative((1024/9)*dc+36*hy
        -4*sq(J/t-np.einsum('ij,iab,jbc->jac',C,A,Q@(Ik-Fr)@Q)))
    N = np.einsum('iab,ibc,lcd->ilad',A.transpose(0,2,1),Id-P,A)
    V = inner(N.transpose(0,1,3,2),Mij)
    nonnegative(2.5*cost0-abs(V))
    nonnegative(np.sqrt(8*hx*dx)-abs(inner(u,U@Ph@Er)-V))
    h0 = (sq(Z[2])+sq(R[2]))/2
    nonnegative(3.5*np.sqrt(delta*eta)-abs(h0-h))
    g = (np.array([z0.flatten() for z0 in Z]))
    r = (np.array([z0.flatten() for z0 in R]))
    neg = (g-r)@(g-r).T/2
    pos = (g+r)@(g+r).T/2
    mass = sq(X)+sq(Y)
    a = Z[0]+Z[1]+R[0]+R[2]
    b = Z[0]+Z[2]+R[0]+R[1]
    coef = (s-2)*(s+1)/(2*s)
    kap = .15
    val = s*mass-4*K.sum()-coef/2*(sq(a)+sq(b))+coef**2/(4*(coef+4))*sq(a-b)
    g0 = (s-2)*(s+3)/s
    b0 = (s-2)*(s+5)/(2*s)
    rho = (s-2)*(s-3)/(3*s)
    y = (s-2)*(5*s+9)/(12*s)
    x1 = y+rho
    q0 = (2+coef-xi)/2
    a0 = np.array([[g0,b0,b0],[b0,y+2*kap,q0-2*kap],[b0,q0-2*kap,x1+2*kap]])
    b1 = np.array([[y,-q0],[-q0,x1]])
    raw0 = d0+inner(a0,neg)+inner(b1,pos[1:,1:])+rho*(3*p-(sq(Z[1])+sq(R[1]))/2)
    near(val,raw0+(coef**2/(4*(coef+4))-kap)*sq(a-b)-3*rho*(h0-h))
    return dict(lhs=val,main=main,hx=hx,hy=hy,dx=dx,delta=delta,DG=DG,dc=dc,
                d0=d0,side=sq(side)**.5,equal=sq(Z[0]-R[0])**.5,
                eta=eta,parts=dhat)


def first_pass(X,Y,Ph,Qh,s,parts):
    d,k = (n//4 for n in X.shape[1:])
    xx,_ = split(I,X,False)
    yy,_ = split(F,Y.transpose(0,2,1),False)
    yy = yy.transpose(1,0,2,4,3)
    Er = np.array(projections(I,k))
    Fl = np.array(projections(F,d))
    Id,Ik = np.eye(4*d),np.eye(4*k)
    A,B,H,J = xx[0,0],yy[0,0],xx[1,1],yy[1,1]
    signs = C[:,:,None,None]
    t = 2/s
    errors = [B@Ph[:,None]@Er[:,None]-signs*(Fl@Qh@A[:,None]),
              -signs*((Id-Fl)@Qh@A[:,None])+J@Ph[:,None]@Er[:,None]/t,
              B@Ph[:,None]@(Ik-Er)[:,None]-signs*(Fl@Qh@H[:,None])/t,
              -signs*((Id-Fl)@Qh@H[:,None])/t]
    for v,(i,j) in zip(errors,pairs):
        nonnegative((64/9)*parts[i,j]-sq(v))
    near(sum(map(sq,errors)),sq(sum(errors)))
    total = np.sum(signs*sum(errors),axis=1)
    check = np.einsum('ij,jab->iab',C,B)@Ph-A-H/t+np.einsum('ij,jab->iab',C,J)@Ph@Er/t
    near(total,check)
    nonnegative((16/3)**2*np.sum(parts)-sq(total))


def arbitrary(d,k,s,theta):
    X,P,Ph = records(I,d,k,theta)
    y,Q,Qh = records(F,k,d,theta)
    Y = y.transpose(0,2,1)
    r = raw(X,Y,P,Ph,Q,Qh,s)
    w = raw(X.transpose(0,2,1),Y.transpose(0,2,1),Ph,P,Qh,Q,s)
    near(r['lhs'],w['lhs'])
    first_pass(X,Y,Ph,Qh,s,w['parts'])
    first_pass(X.transpose(0,2,1),Y.transpose(0,2,1),P,Q,s,r['parts'])
    for a,b in ((r,w),(w,r)):
        val = a["lhs"]
        f,rev,m,hx,hy = a['dc'],b['dc'],a['DG'],a['hx'],a['hy']
        dx,h = a['dx'],a['delta']
        upper = 16/3*rev**.5+(1024/9*f+36*hy)**.5
        nonnegative(upper-a['side'])
        nonnegative(3*dx+dx**.5*(a['equal']+(8*hx)**.5+upper)+a['main'])
        nonnegative(a['d0']-f+h**.5*(41*f**.5+21*rev**.5+50*m**.5))
        nonnegative(val-f-m/400+h**.5*(41*f**.5+21*rev**.5+58*m**.5))
        nonnegative(val-m/800+400000000*h)
    return r['delta']/r['DG'],r['main']


def robust():
    out = []
    for theta in (0.,1e-8,.002,.5):
        for s in (103/20,5.197042499290087,6.):
            for d,k in [(1,1),(2,3),(3,2),(4,4)]:
                for _ in range(4):
                    out.append(arbitrary(d,k,s,theta))
    x = np.array(out)
    if not np.min(x[:,1]) < -1e-4 or not np.max(x[:,1]) > 1e-4:
        raise ArithmeticError("missing both signs of the main interaction")
    print("Tested",len(out),"support perturbations in both orientations.")
    print("Small positive ratios",sum(1e-25 < y*320000000000 < 1 for y in x[:,0]))


def rotated():
    # The last example checks both sides of the spectral criterion.
    s = 5.197042499290087
    for angle in (0.,1e-6,np.pi/4):
        u = np.eye(4)
        a,b = np.cos(angle),np.sin(angle)
        u[:2,:2] = [[a,-b],[b,a]]
        v = np.eye(4)
        v[:2,:2] = np.array([[1,1],[1,-1]])/np.sqrt(2)
        X = np.array([np.outer(r,z) for r,z in zip(u.T,v.T)])
        X[2:] = 0
        Y = F @ X.transpose(0,2,1) @ F.T
        P,Ph = np.array(projections(u,1)),np.array(projections(v,1))
        Q,Qh = F @ P @ F.T,F @ Ph @ F.T
        w = raw(X,Y,P,Ph,Q,Qh,s)
        near(w["eta"],2.)
        near(w["delta"],4*a*a*b*b)
        if angle > 0 and not w["delta"] > 0:
            raise ArithmeticError("expected positive leakage")
        passed = 32*10**10*w["delta"] <= w["eta"]
        if passed != (angle < 1e-4):
            raise ArithmeticError("spectral examples")
    print("Checked the exact, small positive and large rotation cases.")


if __name__ == '__main__':
    main()
    robust()
    rotated()
