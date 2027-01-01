"""Completing a square with one diagonal joint singlet test.

All quantities refer to verified four-spin probabilities in a consistent
local basis. A matching chooses one of its two edges uniformly. Discard
the edge label after bilateral twirling. See docs/routing.md.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json

from .geometry import down, up
from .spectra import _MISSING, _keys, bounds, require_report, same_json
from .valence import _unit, _clip, OBS, _window

KEYS=("horizontal","vertical","diagonal")
ZERO=Q(0)
ONE=Q(1)
TOTAL=Q(3,2)


def _long(x,y,z):
    """sqrt(x) > sqrt(y) + sqrt(z) with all arguments nonnegative."""
    return x>y+z and (x-y-z)**2>4*y*z


def _corner(lows):
    """Does the all-lower corner define physical projections?"""
    return sum(lows)<=TOTAL and all(not _long(x,y,z) for x,y,z in
        (lows[i:]+lows[:i] for i in range(3)))


def _compatible(boxes):
    """One exact point or an exhaustive failure. No sampled grid."""
    l,h=map(list,zip(*boxes,strict=True))
    if sum(l)>TOTAL:
        return None
    if _corner(l):
        return dict(form="lower endpoints",values=[str(x) for x in l])
    i=l.index(max(l))
    sides=[k for k in range(3) if k!=i]
    a=l[i]
    # The longest square root can be fixed at its lower endpoint.
    # The two shorter lengths must add to it at minimum mass.
    for j,k in (sides,list(reversed(sides))):
        for b in (a/4,l[j],h[j]):
            if b>a:
                continue
            # At this point the remaining squared length is
            # a+b-2 sqrt(a*b). Include tangencies in all tests.
            if not l[j]<=b<=h[j]:
                continue
            if a+b<l[k] or (a+b-l[k])**2<4*a*b:
                continue
            limit=min(h[k],TOTAL-a-b)
            if limit<0 or (a+b>limit and (a+b-limit)**2>4*a*b):
                continue
            return dict(form="difference of square roots",longest=KEYS[i],pinned=KEYS[j],
                        long_squared=str(a),pinned_squared=str(b),remaining=KEYS[k])
    return None


def table(boxes):
    if not isinstance(boxes,(tuple,list)) or len(boxes)!=3:
        raise ValueError("give three intervals, using [0,1] for an unmeasured assignment")
    intervals=tuple(map(_unit,boxes))
    corner=_compatible(intervals)
    if not corner:
        return dict(status="inconsistent",construction=None,edges=None)
    lows,highs=map(list,zip(*intervals,strict=True))
    rows={}
    for i,k in enumerate(KEYS):
        other=sum(lows)-lows[i]
        upper=min(highs[i],TOTAL-other)
        if upper<lows[i]:
            raise ArithmeticError("failed probability consistency")
        low=_clip(2*lows[i]-1)
        high=max(ZERO,min(upper,(4*upper-2*other)/3))
        if high<low:
            raise ArithmeticError("inverted concurrence interval")
        rows[k]=dict(pair_concurrence_lower_each=down(low,10),
                     exported_lower=down(low,10),exported_upper=up(high,10),
                     verdict="entangled" if low else "separable" if not high else "unresolved")
    return dict(status="compatible",construction=corner,edges=rows)


def _route(first,second):
    if any(x["status"]!="compatible" for x in (first,second)):
        return "inconsistent"
    def is_pattern(q,labels):
        return all(q["edges"][k]["verdict"]==x for k,x in zip(KEYS,labels,strict=True))
    if (is_pattern(first,("entangled","entangled","separable"))
            and is_pattern(second,("separable","separable","entangled"))):
        return "sides to diagonals"
    return "unresolved"


def routing_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","normalization","sites","before","after"))
    if (data["schema"]!="qr-routing/1" or data["kind"] not in ("summary","fit","measurement","design","simulation")
        or data["normalization"]!="joint-singlets-consistent-local-axes"
        or not isinstance(data["sites"],list) or len(data["sites"])!=4
        or not all(type(s) is str and s and s.strip()==s for s in (data["source"],data["assumptions"],*data["sites"]))
        or len(set(data["sites"]))!=4):
        raise ValueError("specify cyclic site labels, source and joint calibration hypotheses")
    rows=[]
    for setting in ("before","after"):
        s=data[setting]
        _keys(s,KEYS)
        rows.append(table([bounds(s[k]) for k in KEYS]))
    result=dict(status=_route(*rows),before=rows[0],after=rows[1],sites=data["sites"],
        source=data["source"],kind=data["kind"],assumptions=data["assumptions"],
        scope="Verdicts concern random-edge, label-discarded, twirled outputs. The lower limits also apply to each original pair.",
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("routing report mismatch")
    return result


def design(error=Q(".05"),start=0):
    """Evaluate a one-sided prospective diagonal measurement with real mean inputs."""
    if type(error) is not Q or not 0<=error<=1 or type(start) is not int or start not in (0,1):
        raise ValueError("specify a start and probability error")
    a,b,c=OBS["preparations"]
    first=table((*_window([a,b][start],error),(ZERO,ONE)))
    ends=_window(c,error)
    grid=[]
    for j in range(51):
        low=Q(j,50)
        last=table((*ends,(low,ONE)))
        grid.append(dict(diagonal_lower=str(low),status=_route(first,last),result=last))
    return dict(kind="proposed diagonal test",start=[a,b][start]["id"],error=str(error),first=first,grid=grid)
