"""Face moment enclosures and cubic invariants for the full directional test."""
from axis_moments import *
from tip import root,ONE
from math import factorial
def up(x):return root(x)+Q(1,ONE)
def r(x):return Q(str(x))
# Rounded face areas common to the comparison and exact geometries.
areas=[(r(.43801),r(.438015)),(r(.30522),r(.305230)),(r(.55258),r(.552594))]
count=[24,24,6]
l2=[Q(5,4),Q(3,2),Q(1)]
def total(x):return sum(c*y for c,y in zip(count,x))
def low(x):return total([l*y for (l,u),y in zip(areas,x)])
def high(x):return total([u*y for (l,u),y in zip(areas,x)])
def caps():
    p0=low([1]*3);p1=high([1]*3)
    assert 3*r(7.05)<p0 and p1<3*r(7.052)
    err=2*(high(list(map(up,l2)))-24)
    print("defect above exact tilt, in millionths",int(err*10**6)+1)
    assert 0<err<r(.082)
    # Taylor expansion on the sphere of sum of fourth powers around each site axis.
    s4=[r(.68),r(.5),r(1)];s6=[r(.52),Q(11,36),Q(1)]
    b=up(err*high([16*(h-g*g)/root(w) for h,g,w in zip(s6,s4,l2)]))
    A=high(s4)+b+err*max((6-2*h)/root(w) for h,w in zip(s4,l2))
    B=low(s4)-b-err*max(2*h/root(w) for h,w in zip(s4,l2))
    cross=(p0-A)/6
    diag=(p0/3-3*(p1-B)/6)/2
    print('mixed normal moments in millionths above',int(cross*10**6),int(diag*10**6))
    # The trace part has covariance at least 10*(.16)^2/3.
    H=r(1.26)-10*r(.16)**2/3
    eta=r(.518)
    for c,a in [(cross,H/6),(diag,H/4)]:
        g=(eta-Q(1,2))*r(7.05)+(1-eta)*c
        coeff=r(1.196)-eta*a/g
        print('even reduced mass above',int(coeff*10**6),'millionths')
        assert g>0 and coeff>r(1.01)
    return err
def geometry(f,err):
    g,h=((5,1),(2,3),(1,1))[f]
    # u and v are the unnormalized orthogonal parameters of axis_moments.py.
    fac=[r(2.251),r(2.487),r(1)][f]
    u0=[-r(.016),r(.234),r(0)][f]
    l,m=areas[f]
    J=1+r(.000003)
    mass=avg=xx=yy=rad=Q()
    inc=r(.00004)
    for tri in region(f):
        x=[u-u0 for u,v in tri];y=[v for u,v in tri]
        w=abs(cross(*tri))/2*fac*J
        mass+=w
        avg+=ipower(x,1)*w
        xx+=ipower(x,2)*w*g;yy+=ipower(y,2)*w*h
        rad=max(rad,max(g*a*a+h*b*b for a,b in zip(x,y)))
    rad=up(rad)
    tau=up(max(xx,yy)/l)+inc
    planar=(abs(avg)*up(Q(g))+(mass-l)*rad)/l+inc
    nmax=nmean=Q()
    if f==0:
        H=root(Q(5))/4+r(.014)
        # The graph over the first pentagon can deviate from the chosen height.
        nmax=max(H-r(.230)*root(Q(5)),r(.295)*up(Q(5))-H)+inc
        # The true area mean height by the cone volume and the normal defect.
        rho=up((xx+yy+2*abs(u0*avg)*g+u0*u0*g*mass)/l)+inc
        delta=err/(24*root(l2[0])*l)
        nmean=max(abs(Q(1,4)/l-H),abs(Q(1,4)/m-H))+rho*up(delta)+r(.67)*delta/2+inc
    if f==1:nmax=up(Q(6))*r(.023)+inc
    if f==2:planar=Q()
    m1=up(planar**2+nmean**2) if f<2 else Q();m2=tau*tau+nmax*nmax
    radius=up((rad+inc)**2+nmax**2)
    print('face',f+1,'mean, second moment, radius in millionths below',
        *[int(t*10**6)+1 for t in (m1,m2,radius)])
    # Integrals of squared distance and normal distance to the site midpoint.
    tangent=up((xx+yy+2*abs((u0-[Q(),Q(1,4),Q()][f])*avg)*g+(u0-[Q(),Q(1,4),Q()][f])**2*g*mass)/l)+inc
    normal=nmax+(r(.014) if f==0 else Q())
    return m1,m2,radius,tangent,normal
def volumes(G):
    s=high([1]*3)/3
    D=high(l2)/3
    E=low(l2)/3
    # fourth moment of site jumps in the axis and body diagonal directions
    A=low([r(1.0625),r(1.125),Q(1)])/3
    B=(low([d*d for d in l2])-3*high([r(1.0625),r(1.125),Q(1)])/3)/6
    fourth=min(A,A/3+2*B)
    z=high([up(d)*(d/4+t*t+3*n*n+2*n*t*e)
       for d,(_,_,_,t,n),e in zip(l2,G,map(r,[.111,.176,0]))])/120
    proj=64/(D*s)
    gain=(Q(1,12)-Q(3,2)*r(1.415)**2/360)*fourth/D
    print('site projection prefactor above',int(proj*10**6),'volume variance below',int(z*10**6)+1,'jump gain above',int(gain*10**6))
    assert z<r(.086) and proj>r(.990) and gain>r(.05)
    # (1-.010-.040 r²)(1-.05 r²) <= .99 (1-.043 r²)^2 on [0,2.01].
    assert r(.04)+r(.99)*r(.05)-r(.99)*r(.086) > r(2.01)*(r(.04)*r(.05)-r(.99)*r(.043)**2)
def run():
    err=caps()
    G=[geometry(f,err) for f in range(3)]
    for i,lim in enumerate([[.034,.049,.446],[.020,.035,.382],[0,.066,.501]]):
        assert all(G[i][j]<=r(a) for j,a in enumerate(lim))
    volumes(G)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()

