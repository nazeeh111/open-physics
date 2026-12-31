from refine_eps import *
def initial_general(t,delta,epsbound,lam=None):
    if lam is None:
        a,b,z,c,d,w,l,x=t
        h=k=i=j=ii=jj=r=0*a
    else:
        a,b,z,c,d,w,x,h,k,i,j,ii,jj,r=t
        l=lam+(0*a) if isinstance(lam,int) else a*0+lam
    zero=a*0
    one=zero+1
    def lift(x):
        return Dual(x,[zero])
    M=one+delta
    eps=Dual(zero+epsbound,[one])
    m=[lift(one),lift(M),eps,eps*lift(l)]
    u=lift(((one+M)/8).sqrt())+eps*lift(x)
    v=eps*lift(r)
    Q=[tuple(lift(x) for x in p) for p in [(zero,zero,one),(zero,zero,-one),(a,b,h),(c,d,k)]]
    V=[(u,lift(zero),v),(-u,lift(zero),-v),(lift(i),lift(j),lift(z)),(lift(ii),lift(jj),lift(w))]
    return m,Q,V
def eq(t,delta,epsbound,lam,k):
    m,Q,V=initial_general(t,delta,epsbound,lam)
    q,u=expand(m,Q,V,k)
    f=centered_square(m,V)-u[0]
    if lam is None:
        out=[f,*u[2::2]]
    else:
        mom=sum(m[i]*m[j]*dot(diff(Q[i],Q[j]),diff(V[i],V[j])) for i,j in PAIRS)/sum(m)
        out=[mom,f,*u[1:]]
    return [x.grad[0] for x in out]
def check(seed,general,nb,rb,db):
    x=[Box.enclose(s[:74]) for s in seed.split()]
    if general:
        lam=x.pop(6).widen(SCALE//10**db)
        x+= [Box(0,0)]*7
        delta=Box(0,SCALE//10**db)
    else:
        lam=None
        delta=Box(0,0)
    n=len(x)
    rad=SCALE//10**rb
    X=[a.widen(rad) for a in x]
    eps=Box(0,SCALE//10**nb)
    k=12 if general else 14
    t=time.time()
    f=eq(x,delta,eps,lam,k)
    print('F time',time.time()-t,flush=True)
    j=[a.grad for a in eq(variables(X),delta,eps,lam,k)]
    print('J time',time.time()-t,flush=True)
    inv=inverse([[a.midpoint() for a in row] for row in j])
    C=[[Box.enclose(a) for a in row] for row in inv]
    z=max(dot(row,f).magnitude() for row in C)
    y=max(sum((dot(row,col)-int(i==k)).magnitude() for k,col in enumerate(zip(*j))) for i,row in enumerate(C))
    print('n',n,'correction',z/SCALE,'norm',y/SCALE,'ratio',(z*SCALE+y*rad)/(SCALE*rad))
    a=eq(X,delta,eps,lam,16)[-1]/153
    print('coefficient',a.lo/SCALE,a.hi/SCALE,'width',(a.hi-a.lo)/SCALE)
if __name__=='__main__':check(open('eps0.txt').read(),*map(int,sys.argv[1:]))
