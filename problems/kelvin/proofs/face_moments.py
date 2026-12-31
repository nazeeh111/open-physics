"""Uniform moments in the tangent and normal directions, via signed triangle covers."""
from orbits import *
def face(f,err):
    g,h=((5,1),(2,3),(1,1))[f]
    J=[r(2.251),r(2.487),r(1)][f]*(1+r(.000003))
    j=root(Q(g*h))*(1-r(.000003))
    u0=[-r(.016),r(.234),r(0)][f]
    l,m=areas[f]
    M=Q();b=Q();ax=ay=Q();bx=by=Q();cx=cy=Q();dx=dxy=dy=Q();radius=Q()
    for n,t in enumerate(region(f)):
        v=abs(cross(*t))/2
        # Remove an inward strip on each side of the chord polygon for a lower integral.
        if n<len(cycles[f]):
            p,q,k=t;t2=p,q,(p[0]+q[0]-k[0],p[1]+q[1]-k[1]);sign=-1
        else:
            t2=t;sign=1
        x=[a-u0 for a,w in t];y=[w for a,w in t]
        X=[a-u0 for a,w in t2];Y=[w for a,w in t2]
        radius=max(radius,max(g*a*a+h*w*w for a,w in zip(x,y)))
        M+=J*v;b+=J*v*ipower(x,1)
        ax+=J*v*g*ipower(x,2);ay+=J*v*h*ipower(y,2)
        bx+=sign*j*v*g*ipower(X,2);by+=sign*j*v*h*ipower(Y,2)
        p=[a+w for a,w in zip(x,y)];q=[a-w for a,w in zip(x,y)]
        a=ipower(x,3)
        cx+=J*v*g*a
        cy+=J*v*h*((ipower(p,3)+ipower(q,3))/2-a)
        a=ipower(x,4);c=ipower(y,4)
        dx+=J*v*g*g*a;dy+=J*v*h*h*c
        dxy+=J*v*g*h*((ipower(p,4)+ipower(q,4))/2-a-c)/2
    # The symmetric projections have no odd moments in the second coordinate.
    rad=up(radius);delta=M-l
    assert delta>=0
    eps=r(.00001)
    mean=(abs(b)*up(Q(g))+delta*rad)/l+eps
    if f==2:mean=Q()
    low2=root(min(bx,by)/m)-eps
    high2=up(max(ax,ay)/l)+eps
    m3=(up(Q(g))*max(abs(cx),abs(cy))+delta*rad**3)/l+eps
    if f==2:m3=Q()
    m4=max(dx,dy,dxy)/l+eps
    nmax=nmean=Q()
    if f==0:
        H=root(Q(5))/4+r(.014)
        nmax=max(H-r(.230)*root(Q(5)),r(.295)*up(Q(5))-H)+4*eps
        rho=up((ax+ay+2*abs(u0*b)*g+u0*u0*g*M)/l)+eps
        cur=err/(24*root(l2[0])*l)
        nmean=max(abs(Q(1,4)/l-H),abs(Q(1,4)/m-H))+rho*up(cur)+r(.67)*cur/2+eps
    if f==1:nmax=up(Q(6))*r(.023)+4*eps
    data=mean,low2,high2,m3,m4,rad+eps,nmean,nmax
    print('face',f+1,'in millionths, entry two rounded down, other entries up',*[int(a*10**6)+(i!=1 and a!=0) for i,a in enumerate(data)])
    return data
# in millionths
bounds=[[16500,171000,203000,3800,3300,436000,28000,87000],
        [19500,138000,177000,3600,2000,377000,0,57000],
        [0,180000,256000,0,7500,501000,0,0]]
def audit():
    E=caps()
    for i,z in enumerate(bounds):
        for j,(a,b) in enumerate(zip(face(i,E),z)):
            assert ((a>=Q(b,10**6)) if j==1 else (a<=Q(b,10**6)))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    audit()

