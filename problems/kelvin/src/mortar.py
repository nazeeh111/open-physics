"""Numerical search for relaxed trace spaces and phase coverage of the smooth comparison.
The exact part of this project does not depend on NumPy or SciPy.
"""
from stiffness import *
def base(n,kind='poly'):
    k=np.arange(20)
    # normalized polynomial moments, with k=0 the mean, parity is simple under reversal.
    if kind=='poly':L=np.polynomial.legendre.legvander((2*k-19)/19,n-1)
    elif kind=='step':L=np.eye(n)[k*n//20]
    elif kind=='cos':L=np.cos(np.pi*(k[:,None]+.5)*np.arange(n)[None,:]/20)
    elif kind=='dyad':
        assert n==4
        L=np.eye(n)[np.searchsorted([4,10,16],k,side='right')]
    else:raise ValueError(kind)
    z=np.linalg.qr(L,mode='complete')[0]
    if kind=='poly' or kind=='cos':assert np.max(abs(z[::-1,:n]-z[:,:n]*(-1.)**np.arange(n)))<1e-9
    else:assert np.max(abs(z[::-1,:n]-z[:,:n][:,::-1]))<1e-9
    return z
def reduce(C,n,kind='poly'):
    M=base(n,kind)
    X=la.block_diag(*([M[:,:n]]*4),1)
    Y=la.block_diag(*([M[:,n:]]*4),np.zeros((1,0)))
    assert np.max(abs(Y.T@X))<1e-10
    def red(A):
        B=Y.T@A@X
        a=X.T@A@X-B.T@la.cho_solve(la.cho_factor(Y.T@A@Y),B)
        return (a+a.T)*.5
    return np.array([red(A) for A in C])
def edge_offsets(E,n):
    count=0;offsets={}
    for e,labels in sorted(E.items()):
        for j,lab in enumerate(labels):
            offsets[e,lab]=[count+h for h in range(1 if len(labels)==1 else 2) if h<=j<=h+1]
        count+=1 if len(labels)==1 else 2
    assert count==296
    return offsets
def index_blocks(S,E,n,kind):
    offsets=edge_offsets(E,n)
    blocks=[]
    for y,(f,pair,H) in S.items():
        src=[];dst=[];mult=[];pos=[]
        for i,(side,rev,loc) in enumerate(H):
            for j in offsets[side,pair]:
                ix=np.arange(n)
                l=(ix[::-1] if rev and kind in ('step','dyad') else ix)
                mul=(-1)**ix if rev and kind in ('cos','poly') else ix*0+1
                src.extend(ix+i*n);dst.extend(l+j*n);mult.extend(mul);pos.extend([loc]*n)
        for i,c in enumerate(pair):
            src.append(4*n);dst.append(296*n+c);mult.append((-1)**i);pos.append(off(lift(cells[c],y[0])))
        blocks.append((f,np.array(src),np.array(dst),np.array(mult),np.array(pos)))
    return blocks
def sparse_form(C,blocks,n):
    i,j,U,T=[],[],[],[]
    for f,a,b,w,p in blocks:
        z=np.repeat(b,len(b));i.extend(z);j.extend(np.tile(b,len(b)))
        U.extend((C[f][np.ix_(a,a)]*(w[:,None]*w)).ravel())
        T.extend((p[None,:,:]-p[:,None,:]).reshape((-1,3)))
    i=np.asarray(i);j=np.asarray(j);U=np.asarray(U);T=np.asarray(T)
    ix=13+T@np.array([1,3,9])
    assert np.max(abs(T))<=1
    def form(q,p):
        z=np.exp(1j*np.pi*(np.array(list(product(range(-1,2),repeat=3)))[:,::-1]@np.array(q)))
        val=U*z[ix]
        M=sp.coo_matrix((val,(i,j)),shape=(296*n+8,)*2).tocsc()
        M-=sp.diags([0.]*(296*n)+[1/p]*8,format='csc')
        return M
    return form
def sparse_negative(M):
    # Numerical inertia by unpivoted symmetric LU if stable.
    A=sp.linalg.splu(M,permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0,options={'SymmetricMode':True})
    assert np.array_equal(A.perm_c,A.perm_r)
    v=A.U.diagonal()
    assert np.max(abs(v.imag))<1e-6*max(abs(v))
    return int(np.sum(v.real<0))-8
def count_test(F,Ps,dirs,nums):
    return np.array([[[sparse_negative(F(y*r,p)) for r in nums] for y in dirs] for p in Ps])
def scout(h,nlist=(1,2,3,4,5,7),lamlist=(0.,.15,.45,.8)):
    dirs=np.array([[1.,0,0],[1,1,0],[1,1,1],[.9,.4,.12]])
    dirs/=np.linalg.norm(dirs,axis=1)[:,None]
    for lam in lamlist:
        V=trace(h,lam)
        for n in nlist:
            t0=time.time()
            C=reduce(V,n)
            F=sparse_form(C,index_blocks(S,E,n,'poly'),n)
            p=.75
            result=[]
            for v in dirs:
                a=0;b=1/max(v)
                for i in range(7):
                    r=(a+b)/2
                    idx=sparse_negative(F(v*r,p))
                    if idx:a=r
                    else:b=r
                result.append(round(b,4))
            print('reduced thresholds',lam,n,'axes, xy, xyz, oblique',result, 'elapsed',round(time.time()-t0,2),flush=True)
if __name__=='__main__':
    path=Path('.scratch/temporary-ubar.npz')
    if path.exists():h=tuple(np.load(path).values())
    else:
        h=prepare(D,.00002)
        np.savez(path,*h)
    scout(h,(1,2,3,4),(0,.15,.4))

