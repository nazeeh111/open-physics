"""Independent bounds on the free triple curve, using the Jacobi edge weights."""

from fractions import Fraction as Q
from itertools import combinations,product

import mirrors as m

A,B,D,H=m.A,m.B,m.D,m.H
# Third and sixth locked dyadic entries.
LIMBS=[
    ["0x1.a1d664e25746bp-2", "-0x1.73ae0704e47c4p-56", "0x1.2dc4a5ae62630p-110", "0x1.4227b875ee8dep-164"],
    ["0x1.5461b79eb4f51p-3", "-0x1.bcdd660153fb3p-57", "-0x1.b3ebca36fd28ep-111", "-0x1.3cd1e23d71bd6p-165"],
]
S,PRESSURE=(sum(Q(float.fromhex(x)) for x in r) for r in LIMBS)
CHORD=(S,S-B,S-A)
L2=sum(x*x for x in CHORD)


class I:
    """Small rational intervals. Every operation ends with outward dyadic rounding."""
    __slots__ = ("lo","hi")
    def __init__(self,a,b=None):
        if isinstance(a,I):
            assert b is None
            self.lo,self.hi=a.lo,a.hi
        else:
            self.lo=m.down(Q(a))
            self.hi=m.up(Q(a if b is None else b))
            assert self.lo<=self.hi
    def __add__(self,b):
        if not isinstance(b,I):
            b=I(b)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,b):
        return self+(-b)
    def __rsub__(self,b):
        return b+(-self)
    def __mul__(self,b):
        if not isinstance(b,I):
            b=I(b)
        c=(self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return I(min(c),max(c))
    __rmul__=__mul__
    def __truediv__(self,b):
        if not isinstance(b,I):
            b=I(b)
        assert b.lo>0
        return self*I(1/b.hi,1/b.lo)
    def __rtruediv__(self,b):
        return I(b)/self
    def __abs__(self):
        return max(-self.lo,self.hi)
    def __repr__(self):
        return "["+m.report(self.lo,True,7)+","+m.report(self.hi,digits=7)+"]"
    def __getitem__(self,k):
        return (self.lo,self.hi)[k]
    def intersect(self,b):
        return I(max(self.lo,b.lo),min(self.hi,b.hi))
    def enlarge(self,err):
        return I(self.lo-err,self.hi+err)


def sym(q):
    return I(-q,q)


def root(x):
    return I(m.root(x),m.high_root(x))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def unit(x):
    t=root(sum(Q(a)**2 for a in x))
    return tuple(a/t for a in x)


X=unit((1,2,3))
Y=unit((1,-2,1))
Z=unit((4,1,-2))
PLANES={
    "a":(unit((0,1,-2)),unit((1,0,0))),
    "b":(unit((-2,0,1)),unit((0,1,0))),
    "2":(unit((-1,0,1)),unit((-1,-1,-1))),
}
FRAME_ERROR=Q(".00003")
LOWER=m.down(m.root(L2)-Q("1e-8"))
UPPER=Q(".5")


def scalar_checks():
    # X'=(n_b-n_c)/sqrt(3), Y'=-n_2 are orthonormal on the true junction.
    alpha,beta=root(Q(".525")),root(Q(".075"))
    gamma,delta=root(Q(".225")),root(Q(".175"))
    eps=Q(".00456")
    assert (alpha+beta-1/root(1+Q(".111")**2)).hi<eps
    assert alpha.lo>Q(".7245") and beta.lo>Q(".2738")
    p,q=Q(".0063"),Q(".0167")
    assert eps/alpha.lo<p and eps/beta.lo<q
    cross=Q(".082")
    assert delta.hi**2 < alpha.lo*beta.lo
    assert eps/(gamma.lo-delta.hi) < cross
    assert cross+eps/m.root(alpha.lo*beta.lo)<Q(".093")
    assert 2*p<Q(".113")**2 and 2*q<Q(".183")**2
    # Orthonormality and the chord gauge bound spatial speeds even on tips.
    transverse=m.high_root(2*eps/beta.lo)
    za=dot(CHORD,Z).lo
    lower=m.root(1-transverse**2)*za-transverse*m.high_root(L2-za**2)
    assert lower>Q(".46")
    assert (1+Q("1e-8"))*L2/(lower-Q(".0000002"))<UPPER
    assert LOWER>Q(".48")
    # The trace norm error in the projected density, per receiving face.
    # Re-evaluate the bound in geometry/README.md with rounded-up data.
    e=Q(".00000009")
    r=Q(".00000004503")
    h=Q(".14")
    T=Q(".23")*m.high_root(3*m.power(h,-18)+Q("10.1")*m.power(h,7)/Q(".28"))
    iq=1/(1-e)
    dk=iq**2*m.high_root(Q("2.66"))*r+5*iq**3*e*T
    le=Q("1.02")*m.high_root(8)*((1+e)*dk+e*T)
    assert le<Q(".00001")
    # Three edge errors, pressure and arclength drift, mean and pointwise tangents.
    assert (1+2/m.root(3))*Q(".00001")+Q(".000003")<FRAME_ERROR
    assert Q(".27")**2*3>4*Q(".23")**2*m.power(Q(".97"),-18)


def projection(p):
    """Pressure direction projected perpendicular to the reference chord."""
    z = dot(p,CHORD)
    w = tuple(x-u*z/L2 for x,u in zip(p,CHORD))
    x,y,t=(dot(w,h) for h in (X,Y,Z))
    a=x*I(1-Q(".0063"),1)+y*sym(Q(".082"))+t*sym(Q(".113"))
    b=y*I(1-Q(".0167"),1)+x*sym(Q(".093"))+t*sym(Q(".183"))
    return z,a,b/root(3)


def polygon(arcs,j):
    widths=[arcs[name,j][:2] for name in ("b","2","a")]
    corners=set()
    for i,k in combinations(range(3),2):
        for x,y in product(widths[i],widths[k]):
            t=3-i-k
            v=[Q(),Q(),Q()]
            v[i],v[k],v[t]=x,y,-x-y
            if widths[t][0]<=v[t]<=widths[t][1]:
                corners.add(tuple(v))
    assert corners
    return corners


def curvature(points,x,y):
    h=2*PRESSURE/root(3)
    values=[x*(q-h)+y*(b-a) for b,q,a in points]
    return I(min(v.lo for v in values),max(v.hi for v in values))


def primitive_rates(cert,knots,p,unit_tangent=False):
    """Bound d(P dot G)/dt by integrating projected curvature about its mean."""
    arcs={tuple(key):tuple(map(Q,row)) for key,row in cert["robin"]}
    speeds=[]
    for j in range(20):
        k=I(LOWER,UPPER)
        if j not in (0,19):
            k=k.intersect(I(*arcs["2",j][2:]))
            assert all(arcs[name,j][2:]==arcs["2",j][2:] for name in ("a","b"))
        speeds.append(k)
    widths=[v*(knots[k+1]-knots[k]) for k,v in enumerate(speeds)]
    total=sum(widths)
    assert total.hi<=Q(".501")
    chord,x,y=projection(p)
    rate=[None]+[curvature(polygon(arcs,j),x,y) for j in range(1,19)]+[None]
    before=[]
    after=[]
    cross=[]
    zero=I(0)
    for j,w in enumerate(widths):
        a=(sum(widths[:j])+w/2)*w/total
        b=(sum(widths[j+1:])+w/2)*w/total
        if j in (0,19):
            # Singular curvature costs either the full integral, or its
            # first spatial moment divided by the full curve length.
            assert w.hi<Q(".0031")
            t=w.hi
            h=2*PRESSURE/m.root(3)*abs(x)
            c=Q(".27")*(abs(x)+2*abs(y))
            area=h*t+c*m.power(t,16)/Q(".64")
            moment=(h*t*t/2+c*t*m.power(t,16)/Q("1.64"))/total.lo
            before.append(sym(moment if j==0 else area))
            after.append(sym(area if j==0 else moment))
            cross.append(sym(area))
        else:
            z=rate[j]
            before.append(z*a)
            after.append(z*b)
            # The two integrals in an unfinished panel have opposite signs.
            cross.append(I(0,a.hi)*z-I(0,b.hi)*z)
    out=[]
    for j in range(20):
        direction=sum(before[:j],zero)-sum(after[j+1:],zero)+cross[j]
        value=direction.enlarge(FRAME_ERROR)
        if not unit_tangent:
            value=chord+speeds[j]*value+sym(Q("1e-8"))
        out.append(value)
    return out


def free_rates(cert,knots,verbose=False):
    scalar_checks()
    ans={}
    for name,frame in PLANES.items():
        a,b=frame
        x=primitive_rates(cert,knots,a)
        y=primitive_rates(cert,knots,b)
        chord=(dot(a,CHORD),dot(b,CHORD))
        ans[name]=list(zip(x,y))
        for i,c in enumerate(chord):
            z=sum((w[i]*(knots[k+1]-knots[k]) for k,w in enumerate(ans[name])),I(0))
            z.intersect(c)
        if verbose:
            print("Free edge",name,"chord",chord)
            print("velocity at first, middle and final interval",ans[name][0],ans[name][10],ans[name][-1])
    return ans


if __name__=="__main__":
    cert=m.inputs()
    free_rates(cert,list(map(Q,cert["knots"])),True)
