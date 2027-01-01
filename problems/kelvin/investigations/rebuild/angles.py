"""Derive mirror and free-edge speeds from 73 signed coefficient intervals alone."""

from fractions import Fraction as Q
from math import factorial

import free
from free import I,root,sym
import mirrors as m


def velocity_data(cert):
    # The physical radial and edge bounds in the geometry audit.
    knots=list(map(Q,cert["knots"]))
    q={(name,i):I(Q(lo),Q(hi)) for (name,i),(lo,hi,*_) in cert["robin"]
       if name in ("12","24","b","2")}
    assert len(q)==73
    rows={}
    for name in ("12","24"):
        for i in range(0 if name=="12" else 1,19):
            x=q[name,i]
            rows[name,i]=x
            rows["flat"+name,i]=-2*x
    for i in range(1,19):
        rows["b",i]=q["b",i]
        rows["2",i]=q["2",i]
        rows["a",i]=-q["b",i]-q["2",i]
    # The first pass uses a priori bounds on free speeds from the chord gauge.
    speeds={key:I(0) if key[0] not in ("b","a","2") else I(free.LOWER,free.UPPER) for key in rows}
    def table():
        return [((name,i),(*qv[:],*speeds[name,i][:])) for (name,i),qv in rows.items()]

    # Recover the unit tangents in two exact directions perpendicular to the chord.
    x,y,z=free.CHORD
    E=free.unit((z,0,-x))
    F=free.unit((-x*y,x*x+z*z,-y*z))
    assert z*x-x*z==0 and -x*x*y+(x*x+z*z)*y-y*z*z==0
    for _ in range(2):
        temp={"robin":table()}
        a=free.primitive_rates(temp,knots,E,True)
        b=free.primitive_rates(temp,knots,F,True)
        for i in range(1,19):
            def square(q):
                return I(max(0,q.lo,-q.hi)**2,abs(q)**2)
            denom=1-square(a[i])-square(b[i])
            interval=root(free.L2)*(1+sym(Q("1e-8")))/I(m.root(denom.lo),m.high_root(denom.hi))
            for label in ("a","b","2"):
                speeds[label,i]=speeds[label,i].intersect(interval)

    top,right=mirror_rates(knots,rows)
    for j in range(19):
        for label,component,offset in (("12",top[j],m.B),("24",right[j]+m.D,m.H)):
            if label=="24" and j==0:
                continue
            if label=="12":
                a=max(0,component.lo,-component.hi)**2+offset**2
                b=abs(component)**2+offset**2
            else:
                assert component.lo>offset/2
                a=component.lo**2+(offset-component.lo)**2
                b=component.hi**2+(offset-component.hi)**2
            speed=I(m.root(a),m.high_root(b))
            speeds[label,j]=speeds["flat"+label,j]=speed

    info={key:cert[key] for key in ("bridge","knots","patches","oriented_links")}
    info["cells"]=[]
    info["robin"]=table()
    info["mirror_derivatives"]=[[(r.lo,r.hi) for r in rr] for rr in (top,right)]
    print("From 73 q intervals. First, middle and final mirror derivative ranges:")
    for k,arr in (("12",top),("24",right)):
        print(k,arr[0],arr[10],arr[-1])
    return info


def mirror_rates(knots,rows):
    # The projected unit tangent component relative to the exact affine axis
    # differentiates to the turning rate times the affine-axis velocity.
    P=2*free.PRESSURE/root(3)
    assert P.lo>0
    eps=Q(".000015")
    assert Q(".00001")+Q(".000003")<eps
    top=[]
    f=I(0)
    for j in range(19):
        q=rows["flat12",j]
        derivative=m.B*(P-q)
        assert derivative.lo>0
        b=f+derivative*(knots[j+1]-knots[j])
        interval=I(f.lo,b.hi).enlarge(eps)
        assert abs(interval)<Q(".2")
        def convert(x):
            return m.B*x/root(1-x*x)
        top.append(I(convert(interval.lo).lo,convert(interval.hi).hi))
        f=b
    e12,e24=m.terminal_errors()
    # At A, entry omega gives the limiting physical tangent directly.
    angle=m.OMEGA
    sn=sum((-1)**i*angle**(2*i+1)/factorial(2*i+1) for i in range(17))
    cs=sum((-1)**i*angle**(2*i)/factorial(2*i) for i in range(17))
    err=Q(4)**34/factorial(34)
    assert cs+err<0
    tangent=m.B*I(sn-err,sn+err)/I(-cs-err,-cs+err)
    top.append(tangent.enlarge(e12))
    top[-2].intersect(top[-1])

    # On 24 project onto the clockwise perpendicular of (-1,1)/sqrt(2).
    # Starting tangent at D is (-1,sqrt(2))/sqrt(3), giving this component.
    d0=(root(2)-1)/root(6)
    v=m.H/root(2)
    terminal=Q(".006")
    assert terminal==knots[1]
    # The clipped radius along a terminal dominates v*t in the mirror plane.
    # The singular bound is for spatial arclength from the nearer endpoint.
    mag=Q(".27")*m.power(v.lo,-9)
    dterm=mag*m.power(terminal,16)/Q(".64")
    proxy=d0
    accel=[]
    for j in range(20):
        width=knots[j+1]-knots[j]
        if j in (0,19):
            end=proxy+v*sym(dterm)
            q=None
        else:
            q=-rows["flat24",j]
            assert q.lo>0
            end=proxy+v*q*width
        w=I(min(proxy.lo,end.lo),max(proxy.hi,end.hi)).enlarge(eps)
        assert 0<w.lo<=w.hi<Q(".45")
        coeff=m.H*v/2/I(m.root((1-w.hi**2)**3),m.high_root((1-w.lo**2)**3))
        accel.append(coeff*q if q is not None else coeff.hi*mag)
        proxy=end
    # If F differs from its proxy by eps then Z_24' differs by at most
    # half eps. Subtract the exact mean D and center the derivative.
    assert m.H/(2*m.root((1-Q(".45")**2)**3))<Q(".5")
    pos,neg,mid=[],[],[]
    for j,k in enumerate(accel):
        l,r=knots[j:j+2]
        if j in (0,19):
            area=k*m.power(terminal,16)/Q(".64")
            moment=k*terminal*m.power(terminal,16)/Q("1.64")
            pos.append(sym(moment if j==0 else area))
            neg.append(sym(area if j==0 else moment))
            mid.append(sym(area))
        else:
            a=(r-l)*(r+l)/2
            b=(r-l)-a
            pos.append(a*k)
            neg.append(b*k)
            mid.append(I(-b*k.hi,a*k.hi))
    right=[(sum(pos[:j],I(0))-sum(neg[j+1:],I(0))+mid[j]).enlarge(eps) for j in range(20)]
    right[0]=right[0].intersect(right[1].enlarge(e24))
    right[19]=right[19].intersect(right[18].enlarge(e24))
    return top,right


if __name__=="__main__":
    data=velocity_data(m.inputs())
    free.free_rates(data,list(map(Q,data["knots"])),True)
