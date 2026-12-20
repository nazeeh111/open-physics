from bernstein import *
def weights_box(u,v,cap,terms=None,prod=f(.166),j=(-.67,-.75,-.75),k=(-.625,-.87,-.35)):
    po=P(u.n,0);R=f(.062);S=f(.072);ya=f(.28);eps=f(.52)
    ja,jb,jc=map(f,j);ka,kb,kc=map(f,k)
    if terms is None:
        hx=sum(u**i/(2*i+3) for i in range(N))
        hz=sum(v**i/(2*i+3) for i in range(N))
        K=lambda a,b:sum(j*t*a**(i-1)*b**(j-1)for i,j,t in series())
        k1=K(u,v);k2=K(v,u)
    else:hx,hz,k1,k2=terms
    X,Y,D,C=[[F(i==k) for i in range(4)]for k in range(4)]
    G=[po]*16;M=G[:]
    def add(g,r,p,q=None):
        for i in range(4):
            for j in range(4):
                if q==None:h=p[i]*p[j]
                else:h=p[i]*q[j]+p[j]*q[i]
                g[4*i+j]=g[4*i+j]+r*h
    add(G,f(.069)+f(.308)*u,X)
    add(G,f(.0825)+f(.47)*v,Y)
    add(G,f(.0079)/2,Y,D);add(G,-f(.0008),D)
    J=[ja,jb,0,jc];K=[kb,ka,0,kc]
    add(G,-c/3,J);add(G,-c/3,X,J);add(G,-c/3,K);add(G,-c/3,Y,K)
    a=c*hz*(ja-1)-R-k1;b=c*hz*jb;d=c*ja/3-R;l=c*jb/3+c*hz*jc;w=c*jc/3
    add(G,-(1+ya),[d,l-w,0,w])
    add(M,1,Y,[a,b,0,l]);add(M,(1+1/ya)*u,[a-d,b-l+w,0,0])
    extra=[-2*d,-2*w]
    a=c*hx*(ka-1)-S-k2;b=c*hx*kb;d=c*ka/3-S;l=c*kb/3+c*hx*kc;w=c*kc/3
    add(M,1,X,[b,a,d,l])
    add(M,v,[b,a,d,l-w]);add(M,eps*v,[0,0,d,l-w])
    add(M,v*w,[b,a,0,0],C)
    extra.extend([-2*w*(1+v*b),-2*w*v*a,prod])
    add(G,-(1+1/eps)*w*w,C)
    for Z,h in [(X,(f(.568)if cap==F(1,16)else f(.56))/cap*(2-v/cap)),(Y,(f(.368)if cap==F(1,16)else f(.36))/cap*(2-u/cap))]:
        add(G,F(3,2)*h,Z);add(M,F(3,2)*h,Z)
    return G+M+[po+y for y in extra]
def corner(M,u,v,margin=f(.003)):
    den=3*10**10
    def rnd(a):return F(round(a*den),den)
    out=[rnd(g.at(u,v)) for g in M]
    for i in [0,5,36]:out[i]-=margin
    return out
def corners(M,box,margin=f(.003)):
    return [corner(M,u,v,margin)for u,v in product(*box)]
def check_box(M,box,points,degree=23):
    low=None
    H=[bern(t,box,(degree,degree))for t in M]
    m=[F(1),F(1),F(6),f(6.13)]
    weights=[mult((x,y)) for x in m for y in m]*2
    for i,j in product(range(degree+1),repeat=2):
        a=F(i,degree);b=F(j,degree)
        w=[(1-a)*(1-b),(1-a)*b,a*(1-b),a*b]
        t=[F(z.get((i,j),0),d)-sum(v*p[k]for v,p in zip(w,points))for k,(z,d)in enumerate(H)]
        ck(t[32]==t[33]==0)
        for l in range(16,32):t[l]=-t[l]
        g=min(t[0],t[5],t[36])
        t[0]-=g;t[5]-=g
        penalty=sum(p*(max(0,-u)if k%16 in [0,5,10,15] else abs(u))
                    for k,(p,u)in enumerate(zip(weights,t)))
        penalty+=40*(abs(t[34])+abs(t[35]))
        if low==None or low>g-penalty:
            low=g-penalty;loc=(i,j)
    print('Least Bernstein margin times 10^9, rounded down',low*10**9//1,loc,flush=True)
    ck(low>=F(1,4000))

def cases(k):
    ck(k in (23,24,25))
    cap=F(k,100)**2
    M=weights_box(var(2,0),var(2,1),cap,prod=f(.168 if k==25 else .166))
    box=[(0,cap),(F({23:20,24:23,25:24}[k],100)**2,cap)]
    points=[corner(M,u,v,f(.003) if k!=25 else f(.00075)+f(.007)*(1-u/cap))for u,v in product(*box)]
    return M,box,points

def coeff_limits():
    # absolute coefficient majorants. The terms depending on powers
    # of x and z in the skew coefficients have no truncation error.
    t=F(1,16)
    q=F(1,10**8)
    ck(sum(j*y*t**(i+j-2) for i,j,y in series())+q<F(1,2))
    h0=sum(t**i/(2*i+3)for i in range(N))+q
    ck(h0<f(.347))
    M=weights_box(var(6,0),var(6,1),t,tuple(var(6,i)for i in range(2,6)))
    def lip(P):
        return sum(abs(y)*sum(k[2:])*t**sum(k[:2])*F(1,2)**(sum(k[2:])-1)
                   for k,y in P.d.items() if sum(k[2:]))
    m=[1,1,6,f(6.13)]
    d=[x*y for x in m for y in m]*2+[0,0,40,40,0]
    ck(lip(M[32])==lip(M[33])==lip(M[36])==0)
    penalty=q*sum(w*lip(p)for w,p in zip(d,M))
    print('Series perturbation times 10^9, rounded up',-((-penalty*10**9)//1),flush=True)
    ck(penalty<=F(1,20000))
    # First norm bound
    d=c*f(-.67)/3-f(.062);w=c*f(-.75)/3
    g=abs(w)*(3*h0-1)
    n=abs(w)+abs(d-w)/4+g/4+(abs(d)+g)/16
    ck(n<f(.226))
    ck(F(2,3)-F(3,2)*f(1.28)*n*n>=f(.568))
    w=c*f(-.35)/3
    ck(F(2,3)*f(.69)-F(3,2)*(1+1/f(.52))*w*w*F(5,4)**4>=f(.368))
    ck(F(2,3)*f(.31)/(1+F(1,6)+t)>=f(.168))
    ck(f(6.13)**2>36+F(3,2)and 36*f(6.13)**2+162<1600)
def run():
    import verify_scaled as gram
    coeff_limits()
    scalars()
    for k,w in ((23,4),(24,f(3.36)),(25,f(3.17))):
        M,box,points=cases(k)
        left=F({23:20,24:23,25:24}[k],100)
        ck(w>=1/left-1)
        check_box(M,box,points)
        for i,p in enumerate(reversed(points)):
            q,par=gram.verify('box%d-%d.json.gz'%(k,i))
            ck(par==[1,f(1.5),f(1.5),f(.025),w],'wrong spectral interval')
            ck(set(q)=={'common','coeffs'} and [F(t,q['common'])for t in q['coeffs']]==p,
               'wrong target')
    print('All three parameter rectangles and twelve corner inequalities verified.')
if __name__=='__main__':run()
