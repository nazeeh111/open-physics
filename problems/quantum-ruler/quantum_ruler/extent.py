"""Projection width under uncertain site coordinates. All inputs in one frame."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt, lcm
from .geometry import down


def _dot(a, b):
    return sum(i*j for i,j in zip(a,b,strict=True))


def _sub(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))


def _cross(a,b):
    x,y,z=a
    u,v,w=b
    return y*w-z*v,z*u-x*w,x*v-y*u


def _validate(boxes):
    if not 2<=len(boxes)<=32:
        raise ValueError("give two to 32 named sites")
    for name,box in boxes.items():
        if not isinstance(name,str) or not name.strip() or len(box)!=3:
            raise ValueError("give an x,y,z box at each site")
        for lo,hi in box:
            if type(lo) is not Q or type(hi) is not Q or lo>hi:
                raise ValueError("use ordered, rational coordinate intervals")


def _rays(lows,highs):
    """Cover the positive octant by cones of constant projection order."""
    planes={(1,0,0),(0,1,0),(0,0,1)}
    for a in (lows,highs):
        planes.update(_sub(x,y) for x,y in combinations(a,2))
    rays=set()
    for p,q in combinations(sorted(planes),2):
        r=_cross(p,q)
        if max(r)<=0:
            r=tuple(-x for x in r)
        if min(r)>=0 and max(r)>0:
            d=gcd(*r)
            rays.add(tuple(x//d for x in r))
    return sorted(rays)


def width_square(boxes):
    """Smallest squared slab width attained by placing each point in its box."""
    _validate(boxes)
    unit=lcm(*(x.denominator for b in boxes.values() for pair in b for x in pair))
    sites=sorted(boxes)
    best=None
    nrays=0
    # An unsigned slab normal can be assumed to have nonnegative last coordinate.
    for u,v in product((-1,1),repeat=2):
        sign=u,v,1
        l,h=[],[]
        for site in sites:
            pairs=[sorted(int(x*s*unit) for x in bounds) for s,bounds in
                   zip(sign,boxes[site],strict=True)]
            l.append(tuple(pair[0] for pair in pairs))
            h.append(tuple(pair[1] for pair in pairs))
        for r in _rays(l,h):
            nrays+=1
            gap=max(0,max(_dot(r,p) for p in l)-min(_dot(r,p) for p in h))
            axis=tuple(x*s for x,s in zip(r,sign,strict=True))
            item=(Q(gap*gap,unit**2*_dot(r,r)),axis)
            if best is None or item<best:
                best=item
    return best[0],best[1],nrays


def distance_square(a,b):
    """Closest and farthest possible pair distances squared."""
    low=high=Q(0)
    for (l,u),(x,y) in zip(a,b,strict=True):
        low+=max(Q(0),l-y,x-u)**2
        high+=max(abs(l-y),abs(x-u))**2
    return low,high


def sqrt_lower(value,places=10):
    if type(value) is not Q or value<0:
        raise ValueError("nonnegative squared length required")
    unit=10**places
    return Q(isqrt((value*unit**2).__floor__()),unit)


def sqrt_ceiling(value,places=10):
    val=sqrt_lower(value,places)
    return val if val*val==value else val+Q(1,10**places)


def extent(boxes):
    """Width and guaranteed diameter for a set of spin locations."""
    width,normal,nrays=width_square(boxes)
    lo,edge=max((distance_square(boxes[i],boxes[j])[0],(i,j))
                for i,j in combinations(sorted(boxes),2))
    return dict(sites=sorted(boxes),slab_width_squared=str(width),normal=list(normal),
                rays=nrays,slab_width_lower=down(sqrt_lower(width),8),
                diameter_edge=list(edge),diameter_squared_lower=str(lo),
                diameter_lower=down(sqrt_lower(lo),8))
