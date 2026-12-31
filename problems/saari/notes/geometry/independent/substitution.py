import json,random,math
from pathlib import Path
f=json.loads(Path('polys.json').read_text())
P=1000003
def div(x,y): return x*pow(y,-1,P)%P
def mul(*xs):return math.prod(xs)%P
def add(*xs):return sum(xs)%P
def horner(a,u):
    c=0
    for x in reversed(a):c=(c*u+x)%P
    return c
def C(y):return (2*sum(t*t for t in y)-sum(y)**2)%P
def e2(y):return sum(y[j]*y[k] for i,j,k in cyc)%P
def sdet(a):return mul(*[a[j]-a[k] for i,j,k in cyc])
cyc=[(0,1,2),(1,2,0),(2,0,1)]
ratios={'G':set(),'L':set()}
def shape(ell,sg):
    ell=[z%P for z in ell]
    assert sum(ell)%P==1
    D=sdet(ell)
    u,v=e2(ell),mul(*ell)
    H=mul(*(1-2*x for x in ell))
    x=[z**3%P for z in ell]
    dlt=[(x[j]-x[k])%P for i,j,k in cyc]
    z=[(ell[i]**2*(2*x[i]-x[j]-x[k])-(ell[j]**2-ell[k]**2)*dlt[i])%P for i,j,k in cyc]
    h=mul(*z)
    if not all([D,v,H,h]):return False
    m=[div(a,b) for a,b in zip(z,x)]
    M=sum(m)%P
    N=mul(v**3,M)
    S=sum(y*q for y,q in zip(x,z))%P
    W=H*N%P
    if not W or not S:return False
    a2=div(h,N)
    alpha=pow(a2,(P+1)//4,P)*sg%P
    if alpha*alpha%P!=a2:return False
    Q=[-div(alpha*e,y)%P for e,y in zip(dlt,m)]
    assert sum(y*q for y,q in zip(m,Q))%P==sum(y*q for y,q in zip(z,Q))%P==0
    assert sum(y*q*q for y,q in zip(m,Q))%P==S
    assert all((x[i]*x[j]+Q[i]*Q[j]+div(S,M))%P==0 for i,j,k in cyc)
    dx=[(x[j]-x[k])%P for i,j,k in cyc]
    dy=[(Q[j]-Q[k])%P for i,j,k in cyc]
    t=[div(y,z) for y,z in zip(dx,dy)]
    assert all((q+xx*y)%P==0 for q,xx,y in zip(Q,x,t))
    a=sum(t)%P;b=e2(t);c=mul(*t)
    assert sdet(t)
    R=[div(div(2*y*y*S,H)-p*p,q*q) for y,p,q in zip(ell,dx,dy)]
    assert len(set(R))==1
    r=R[0]
    A=(r*a-c)%P
    den=mul(*(i*i+r for i in t))
    if not A or not den:return False
    omega=[div(1,(t[i]-t[j])*(t[i]-t[k])) for i,j,k in cyc]
    def avg(phi):return sum(w*phi(ti) for w,ti in zip(omega,t))%P
    assert avg(lambda y:1)==avg(lambda y:y)==0 and avg(lambda y:y*y)==1
    d=avg(lambda y:div(y,y*y+r))
    k=avg(lambda y:div(y*y,y*y+r))
    w=div(div(1,2)-(2*r+6)*k,2*r*d)
    V=12*((r+3)*d-k*w)%P
    T=div(9*w-(5-3*r)*V,2)
    assert V==div(-3*(3*r+12+b),A) and w==(div((b-r)*V,12)-div(A,4*r))%P
    p2=(-div(3,4)-div(9,4*r)-V*(div(w,4)+T))%P
    q2=(div(9,4)+div(9,4*r)+V*(div(w,4)+div(3*T,2)))%P
    g2x4=-3*V*(1-div(1,r))%P
    h2x4=div(2*(q2-div(27,2*r)-(div(r,2)-1)*V*V-2*V*w),r)
    mom=avg(lambda y:(d*y-k)*div(2*y*y+2*w*y-6,y*y+r)**2)
    eq=(d*g2x4-k*h2x4-div(6*r,den)*(p2-div(q2,r))-div(15*mom,2))%P
    G=div(8*A*A*den*W**4*eq,3)
    X=[div(y*y*v**9,xi) for xi,y in zip(x,m)]
    Y=[mul(xx,(div(q,xi)-T)**2) for q,xi,xx in zip(Q,x,X)]
    L=mul(C(Y),(8*W*W*A)**4)
    def value(table):return horner([horner(row,u) for row in table],v)
    test=dict(E=div(A*W,alpha*D),N=N,h=h,M2=div(e2(m)*N*N,v**3*M*M),H=H,Disc=D*D%P,A=div(a*h,alpha*D),B=b*N%P,C=div(c*N,alpha*D),F=div(-8*T*W**2*A,3),W=W,S=S)
    assert all(value(f[key])==test[key] for key in test), [(key,value(f[key]),test[key]) for key in test if value(f[key])!=test[key]]
    def p(z):return W*((z-4)**2*(b-r)-12*(z+4+r*(z-4)))%P
    def q(z):return W*(r*(10*z*z-56*z+64)+15*z*z-24*z+48)%P
    def co(poly):return [div(poly(1)+poly(-1)-2*poly(0),2),div(poly(1)-poly(-1),2),poly(0)]
    a1,b1,c1=co(p);a2,b2,c2=co(q)
    early=(a1*a1*c2*c2-a1*b1*b2*c2-2*a1*c1*a2*c2+a1*c1*b2*b2+b1*b1*a2*c2-b1*c1*a2*b2+c1*c1*a2*a2)%P
    assert [value(z) for z in f['small']]==[C(X),W*(b+3*r+12)%P,16*p(div(1,4))%P,early]
    for key,y in zip(('G','L'),(G,L)):
        z=value(f[key])
        if not y:assert not z
        else:ratios[key].add(div(y,z));assert len(ratios[key])==1
    return True
rng=random.Random(713)
def run(equalcubes):
    zeta=next(x for i in range(2,30) if (x:=pow(i,(P-1)//3,P))!=1)
    count=0
    while count<128:
        a=rng.randrange(P)
        b=a*zeta%P if equalcubes else rng.randrange(P)
        if shape([a,b,1-a-b],1):
            assert shape([a,b,1-a-b],-1)
            count+=1
    print('direct evaluations',count*2,'two equal cubes',equalcubes,'content ratios',ratios)
run(False);run(True)
