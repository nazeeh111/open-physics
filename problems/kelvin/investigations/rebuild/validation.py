"""Discriminating checks kept separate from the numerical enclosure construction."""

from fractions import Fraction as Q
from math import factorial

import free
import mirrors as m
from free import I,root

# This angular jet is withheld from the free-edge reconstruction.
ANGLE_LIMBS = [
    "-0x1.e121c9aa592b3p-7","-0x1.90355b19778f5p-62",
    "0x1.886440bcef378p-116","0x1.c0c83bf9806b1p-170",
]
PHI = sum(Q(float.fromhex(x)) for x in ANGLE_LIMBS)


def trigonometric(x):
    # |x| < 4, Taylor through degree 33 with exact factorial remainder.
    assert abs(x)<4
    err=Q(4)**34/factorial(34)
    vals=[]
    for r in (0,1):
        a=sum((-1)**j*x**(2*j+r)/factorial(2*j+r) for j in range(17))
        vals.append(I(a-err,a+err))
    return vals


def end_tangents():
    c,s=trigonometric(m.OMEGA)
    u,v=trigonometric(PHI)
    a=(root(Q(2,3)),-(c+root(2)*s)/3,-(s-root(2)*c)/3)
    r=free.unit((-1,0,1))
    d=free.unit((-1,2,-1))
    b=tuple(1/(3*root(3))-root(8)*(x*u+y*v)/3 for x,y in zip(r,d))
    for w in (a,b):
        free.dot(w,w).intersect(I(1))
        assert free.dot(w,free.CHORD).lo>0
    return a,b


def integrated_turn(data,sign=1):
    """Include tip errors without assuming a sign of the singular curvature."""
    knots=list(map(Q,data["knots"]))
    arcs={tuple(key):tuple(map(Q,row)) for key,row in data["robin"]}
    a,b=end_tangents()
    results=[]
    for axis in (free.X,free.Y):
        x,y,t=(free.dot(axis,h) for h in (free.X,free.Y,free.Z))
        ex=x*I(1-Q(".0063"),1)+y*free.sym(Q(".082"))+t*free.sym(Q(".113"))
        ey=(y*I(1-Q(".0167"),1)+x*free.sym(Q(".093"))+t*free.sym(Q(".183")))/root(3)
        left=(free.dot(b,axis)-free.dot(a,axis))
        integral=I(0)
        for j in range(1,19):
            domain=free.polygon(arcs,j)
            if sign<0:
                domain={tuple(-u for u in row) for row in domain}
            # For both signs use only the a priori bounds, never speeds
            # inferred from a particular choice of the sign.
            speed=I(free.LOWER,free.UPPER)
            integral += free.curvature(domain,ex,ey)*speed*(knots[j+1]-knots[j])
        l=free.UPPER*knots[1]
        tip=2*free.PRESSURE*abs(ex)*l/m.root(3)+Q(".27")*(abs(ex)+2*abs(ey))*m.power(l,16)/Q(".64")
        integral=integral.enlarge(2*tip+free.FRAME_ERROR)
        results.append((left,integral))
    return results


def test_turn(data):
    rows=integrated_turn(data)
    for u,v in rows:
        u.intersect(v)
    print("Endpoint turns and integrated signed data (X,Y)",rows,flush=True)
    other=integrated_turn(data,-1)
    x,y=other[1]
    assert y.hi<0<x.lo
    print("Reversing all Robin signs, Y increment",y,flush=True)
    print("The free-edge turn excludes a simultaneous reversal of all Robin signs.",flush=True)


def consistency(cert,reduced,new):
    """Necessary interval intersections using previously unused published fields."""
    pub={tuple(k):tuple(map(Q,v)) for k,v in cert["robin"]}
    for key,row in reduced["robin"]:
        for i in (0,2):
            x,y=pub[tuple(key)][i:i+2]
            p,q=row[i:i+2]
            assert max(x,p)<=min(y,q),(key,i,"arc")
    def tensor(L,e):
        a,b,c=L
        return e*a*a,e*a*b,e*(b*b+c*c),(a*c*e)**2
    count=0
    for key,(_,lo,hi,metrics) in cert["cells"]:
        low,high,cur=new[tuple(key)]
        for a,b,c,d in zip(low,high,map(Q,lo),map(Q,hi),strict=True):
            assert max(a,c)<=min(b,d),(key,"distance")
        for (l,e,j,k),row in zip(metrics,cur,strict=True):
            L,ell,x,y=row[:4]
            assert max(x,Q(j))<=min(y,Q(k)),(key,"density")
            p,h,q,D=tensor(tuple(map(Q,l)),Q(e))
            a,b,c,_=tensor(L,ell)
            i=p-D*a
            r=q-D*c
            assert i>=0 and r>=0 and i*r>=(h-D*b)**2,(key,"tensor")
            count+=1
    assert count==2400 and len(pub)==len(reduced["robin"])==128
    print("Held-out interval consistency passed for 2400 metrics and all 128 speeds.",flush=True)
