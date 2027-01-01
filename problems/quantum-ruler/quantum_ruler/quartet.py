"""Optimal low-defect four-spin weight from two spin correlations.

The data reduce to q, the mean triplet occupation of AB and CD, and
a = -<B.C>. The extrema apply to a single density matrix, which can itself
be the average of many aligned quartets. See docs/quartet.md.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json

from .geometry import down, up
from .plaquettes import sqrt_upper
from .spectra import _MISSING, _keys, bounds, require_report, same_json


def _poly(t):
    return ((32*t-4)*t-8)*t-1


def _above_root(t):
    return t>Q(3,5) and _poly(t)>0


@lru_cache(None)
def critical():
    """Enclose the sharp root for the one-spin cut."""
    lo,hi=Q(".61454"),Q(".61455")
    if _poly(lo)>=0 or _poly(hi)<=0:
        raise ArithmeticError("bad root bracket")
    for _ in range(84):
        mid=(lo+hi)/2
        if _poly(mid)>0:
            hi=mid
        else:
            lo=mid
    return lo,hi


def _ellipse(p,q):
    """p is the central triplet occupation, so a = 3/4 - p."""
    return (p-Q(3,4)+q/2)**2-3*q*(1-q)/4


def physical(q,a):
    """Exact unrestricted four-spin compatibility at a single point."""
    p=Q(3,4)-a
    return (0<=p<=1 and 0<=q<=1 and
            (_ellipse(p,q)<=0 or (q>=Q(1,4) and p+q/2>=Q(3,4))))


def _vertices(constraints):
    """Vertices of a bounded polygon, also allowing a segment or a point."""
    result=set()
    for (u,v,w),(x,y,z) in combinations(constraints,2):
        det=u*y-v*x
        if det:
            p,q=Q(v*z-w*y,det),Q(w*x-u*z,det)
            if all(i*p+j*q+k>=0 for i,j,k in constraints):
                result.add((p,q))
    return result


def compatible(plus,minus,strong,*,translated=False):
    """Eliminate a common positive scale and intersect the quantum region.

    Returns a locally feasible (q,a) or None. Translation adds one
    necessary half-space. Full chain extendibility is not assumed proven.
    """
    # True intensities are a common positive scale times p, 3/2-p, q.
    coeff=((1,0,0),(-1,0,Q(3,2)),(0,1,0))
    ranges=(plus,minus,strong)
    if min(t[0] for t in ranges)<0 or plus[0]+minus[0]<=0:
        raise ValueError("need positive guaranteed P+M and nonnegative intensities")
    base=[(1,0,0),(-1,0,1),(0,1,0),(0,-1,1)]
    if translated:
        # The three-dimer inequality gives a <= 1/10 + 3q/2.
        base.append((1,Q(3,2),-Q(13,20)))
    for (_,hi),a in zip(ranges,coeff,strict=True):
        for (lo,_),b in zip(ranges,coeff,strict=True):
            # If L_b <= u b and u a <= U_a then U_a b >= L_b a.
            base.append(tuple(hi*y-lo*x for x,y in zip(a,b,strict=True)))
    flat=base+[(0,1,-Q(1,4)),(1,Q(1,2),-Q(3,4))]
    points=_vertices(flat)
    if points:
        p,q=min(points)
        return q,Q(3,4)-p
    if all(i+j+2*k>=0 for i,j,k in base):
        return Q(1,2),Q(1,4)  # ellipse center
    points=sorted(_vertices(base))
    for p,q in points:
        if _ellipse(p,q)<=0:
            return q,Q(3,4)-p
    # The strictly convex quadratic attains its constrained minimum at
    # the center or on an edge. Testing all chords includes every edge.
    for (p,q),(a,b) in combinations(points,2):
        x,y=a-p,b-q
        curvature=x*x+x*y+y*y
        t=-((2*p+q-Q(3,2))*x+(2*q+p-Q(3,2))*y)/(2*curvature)
        if 0<t<1 and _ellipse(p+t*x,q+t*y)<=0:
            return q+t*y,Q(3,4)-p-t*x
    return None


def _gain(t):
    """Enclose b(t), the quantum gain at multiplier t."""
    c=2*t-Q(1,2)
    high=(sqrt_upper(c*c+Q(3,4))-c)/2
    return high-Q(1,2*10**12),high


def minimum(q,a):
    """An outward bracket on the forced weight at a physical point.

    For q<=1/6, a>=0 the result is optimal from the two observables.
    Else it is a lower bound, with no upper claim about the minimum.
    """
    if type(q) is not Q or type(a) is not Q or not physical(q,a):
        raise ValueError("unphysical four-spin moments")
    sharp=q<=Q(1,6) and a>=0
    branch="no exclusion"
    lo=hi=Q(0)
    ratio=a/q if q else Q(0)
    if _above_root(ratio/2):
        b=Q(3,8)/(ratio-Q(1,2))
        t=(Q(3,16)/b-b+Q(1,2))/2
        if _above_root(t):
            # The optimal pure singlet lies on the ray through this point.
            lo=hi=q+4*(a-q/2)**2/(3*q)
            branch="singlet mixture"
            sharp=True
        else:
            l,h=critical()
            lo=max(Q(0),(a-2*h*q)/_gain(l)[1])
            hi=(a-2*l*q)/_gain(h)[0]
            branch="critical cut"
    if not 0<=lo<=hi or lo>1:
        raise ArithmeticError("invalid weight")
    return dict(excluded=branch!="no exclusion",branch=branch,
                weight_lower=down(lo,10),optimal=sharp,
                minimum_upper=up(min(hi,Q(1)),10) if sharp else None)


def demonstration():
    """Translation mixture of disjoint two-dimer states, and a product control."""
    amplitude=Q(1,4)
    g=Q(3,16)
    q=amplitude**2*g/(1+amplitude**2*g)
    a=(2*amplitude+amplitude**2/2)*g/(2*(1+amplitude**2*g))
    out=[]
    for name,u,v in [("singlet dimers",Q(0),Q(0)),("translated quartets",q,a)]:
        out.append(dict(state=name,q=str(u),a=str(v),strong_dot=str(u-Q(3,4)),
                        weak_dot=str(-v),local_bound=minimum(u,v)))
    return out


def bridge_report(data,supplied=_MISSING):
    """Compare independent hard bands on three common-gain full spin traces."""
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","normalization","assumptions","symmetry",
                "weak_sum","weak_difference","strong_sum_mean"))
    if (data["schema"]!="qr-bridge/1" or data["kind"] not in
            ("measurement","fit","design","simulation")
            or data["normalization"]!="common-gain-complete-vector-squares"
            or data["symmetry"] not in ("none","isotropic","isotropic-translated-dimers")
            or not all(isinstance(data[k],str) and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("specify spin-half vector squares and the symmetry assumptions")
    plus,minus,strong=[bounds(data[k]) for k in ("weak_sum","weak_difference","strong_sum_mean")]
    symmetry=data["symmetry"]
    translated=symmetry=="isotropic-translated-dimers"
    point=compatible(plus,minus,strong,translated=translated)
    if point is None:
        if translated:
            raise ValueError("incompatible with local or translated dimer bounds")
        raise ValueError("no four-spin state in the supplied bands")
    P,M,D=plus[1],minus[0],strong[1]
    q=3*D/(2*(P+M))
    a=3*(M-P)/(4*(P+M))
    # Every positive witness ratio has its worst case here. If this
    # corner is unphysical and a witness were positive, the quantum
    # bound at that same multiplier would rule out the whole box.
    adverse=physical(q,a)
    if adverse:
        proof=minimum(q,a)
    else:
        if q==0 and a>0 or (q>0 and _above_root(a/(2*q))):
            raise ArithmeticError("incompatible positive quartet witness")
        proof=dict(excluded=False,branch="no exclusion",weight_lower=down(0,10),
                   minimum_upper=None,optimal=False)
    qmax=min(Q(1),3*strong[1]/(2*(plus[0]+minus[0])))
    if translated:
        # A locally attaining state need not have a consistent extension.
        proof.update(optimal=False,minimum_upper=None)
    pairs="open"
    if symmetry!="none" and qmax<=Q(1,2) and 16*qmax*(1-qmax)<=1:
        pairs="separable"
    if translated and qmax<=Q(1,10):
        pairs="separable"
    result=dict(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
        symmetry=symmetry,claim="biseparability of the aligned four-spin mean",
        status="excluded" if proof["excluded"] else "unresolved",
        feasible_local_moments=dict(q=str(point[0]),a=str(point[1])),
        compatibility=("necessary translated bound passed, chain extension unverified"
                       if translated else "four-site moments feasible"),
        adverse_corner=dict(q=str(q),a=str(a),physical=adverse),
        mean_triplet_upper=up(qmax,10),cross_pairs=pairs,certificate=proof,
        scope="Weight in every pure ensemble. Optimality concerns only the two local moments and their bands.",
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("quartet certificate mismatch")
    return result
