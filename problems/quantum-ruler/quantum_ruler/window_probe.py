"""Search spatial probes of finite support and prove their scores.

A probe uses real integer site weights. The search is optional. The checker
reads a supplied vector, verifies a partition bound on all submasks and
checks any LP proofs without invoking the search.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import gcd

from . import linear
from .geometry import down, up
from .spectra import (_MISSING, _keys, bounds, number, cos_range, thermal_floor,
                      compile_input, require_report, same_json)


def _indices(mask):
    while mask:
        i=mask & -mask
        yield i.bit_length()-1
        mask^=i


def _parts(mask):
    """Every subset including the least element, exactly once."""
    first=mask & -mask
    rest=mask ^ first
    other=rest
    while True:
        yield other|first
        if not other:
            return
        other=(other-1)&rest


def _good(locations, goal):
    if len(locations)<goal["count"] or locations[-1]-locations[0]<goal["span"]:
        return False
    if not set(goal["anchors"]).issubset(locations):
        return False
    run=best=1
    for u,v in zip(locations,locations[1:]):
        run=run+1 if v==u+1 else 1
        best=max(best,run)
    return best>=goal["run"]


def _validate(data):
    _keys(data,("schema","kind","source","state","geometry","columns","positions","goal"),
          ("moments","spectrum","nominal"))
    if (data["schema"]!="qr-window/1" or data["kind"] not in ("measurement","simulation","design","fit")
            or data["state"]!="spin-half-trace" or data["geometry"]!="dephased-chain"
            or type(data["source"]) is not str or not data["source"].strip()):
        raise ValueError("declare a trace measurement on a spin-half chain with transverse averaging")
    pos=data["positions"]
    if (type(pos) is not list or not 2<=len(pos)<=12 or any(type(i) is not int for i in pos)
            or pos[0]!=0 or sorted(set(pos))!=pos):
        raise ValueError("use two to twelve distinct increasing integer offsets starting at zero")
    n=data["columns"]
    if n!="bulk" and (type(n) is not int or n<=2*pos[-1]):
        raise ValueError("use the bulk line or a periodic chain longer than twice the probe span")
    goal=data["goal"]
    _keys(goal,("count","span","run","anchors"))
    if (any(type(goal[k]) is not int for k in ("count","span","run"))
            or min(goal["count"]-1,goal["span"],goal["run"])<1
            or type(goal["anchors"]) is not list
            or any(type(i) is not int for i in goal["anchors"])
            or goal["anchors"]!=sorted(set(goal["anchors"])) or not _good(pos,goal)):
        raise ValueError("invalid or unreachable target for this window")
    if ("moments" in data)==("spectrum" in data) or ("nominal" in data and "moments" not in data):
        raise ValueError("provide either moment intervals or an embedded chain spectrum")
    return pos,goal


def _matrix(pos,values):
    return [[values[abs(i-j)] for j in pos] for i in pos]


def _psd(a):
    """Exact Schur complements, including singular faces."""
    while a:
        x=a[0][0]
        if x<0 or (x==0 and any(a[0])):
            return False
        a=[[v if not x else v-r[0]*w/x for v,w in zip(r[1:],a[0][1:],strict=True)] for r in a[1:]]
    return True


def _harmonics(data, pos, supplied):
    """Interval outer cover for the translation averaged trace Fisher matrix."""
    lags=sorted({abs(i-j) for i in pos for j in pos})
    if "moments" in data:
        if set(data["moments"])!={str(k) for k in lags}:
            raise ValueError("supply every distinct lag, including zero")
        box={k:bounds(data["moments"][str(k)]) for k in lags}
        if "nominal" in data:
            _keys(data["nominal"],tuple(map(str,lags)))
            m={k:number(data["nominal"][str(k)]) for k in lags}
        else:
            m={k:(lo+hi)/2 for k,(lo,hi) in box.items()}
        if (not 0<=m[0]<=1 or any(not box[k][0]<=x<=box[k][1] for k,x in m.items())
                or not _psd(_matrix(pos,m))):
            raise ValueError("provide a positive-semidefinite nominal point inside the intervals")
        return box,{},None
    src=data["spectrum"]
    a,b,_,_=compile_input(src)
    if (src["geometry"]!="chain" or src["components"]!="trace/3" or src["state"]!="spin-gibbs"
            or data["kind"]!=src["kind"]):
        raise ValueError("the embedded data must describe the same class of thermal chain trace")
    temp=number(src["temperature_upper_K"])
    cells=[(*bounds(x['q_pi']),thermal_floor(number(x['min_abs_E_meV']),temp)) for x in src['cells']]
    extra=[Q(0)]*(len(a[0])-len(cells))
    lohi={}
    for d in lags:
        lohi[d]=[cos_range(ql,qh,d) for ql,qh,f in cells]
    proofs={}
    def check(key,obj):
        record=linear.solve(a,b,obj) if supplied is _MISSING else supplied["lp"][key]
        value=linear.verify(a,b,obj,record)
        if value is None:
            raise ValueError("inconsistent spectrum, analyze the spectrum in isolation")
        proofs[key]=record
        return value
    box={}
    for d in lags:
        pairs=[(min(f*u,u),max(f*v,v)) for (_,_,f),(u,v) in zip(cells,lohi[d],strict=True)]
        lower=check(f"{d}:lo",[4*u for u,v in pairs]+extra)
        upper=-check(f"{d}:hi",[-4*v for u,v in pairs]+extra)
        box[d]=(lower,upper)

    def combined(a):
        sums=_lags(pos,a)
        obj=[]
        for i,(_,_,f) in enumerate(cells):
            val=sum(z*lohi[d][i][0 if z>0 else 1] for d,z in sums.items())
            obj.append(4*f*max(Q(0),val)/sums[0])
        return check("joint",obj+extra)
    return box,proofs,combined


def _lags(pos,weights):
    """Coefficients of the squared Fourier amplitude including both directions."""
    out={}
    for i,a in zip(pos,weights,strict=True):
        for j,b in zip(pos,weights,strict=True):
            d=abs(i-j)
            out[d]=out.get(d,0)+a*b
    return out


def _score(pos,weights,box):
    lags=_lags(pos,weights)
    return sum(v*box[k][0 if v>0 else 1] for k,v in lags.items())/lags[0]


def _costs(weights):
    """Three times the block cap, in integer units before probe normalization."""
    costs=[0]
    for mask in range(1,1<<len(weights)):
        w=[weights[i] for i in _indices(mask)]
        p=sorted((x for x in w if x>0),reverse=True)
        n=sorted((-x for x in w if x<0),reverse=True)
        costs.append(2*sum(x*x for x in w)+sum(map(abs,w))**2+
                     4*sum(x*y for x,y in zip(p,n)))
    return costs


def _potential(costs,bad):
    """Construct a sharp upper bound for the combinatorial relaxation."""
    v=[0]
    parents=[0]
    for s in range(1,len(costs)):
        best,t=max((costs[i]+v[s^i],i) for i in _parts(s) if bad[i])
        v.append(best)
        parents.append(t)
    s=len(costs)-1
    selected=[]
    while s:
        selected.append(parents[s])
        s^=parents[s]
    return v,selected


def _prove(costs,bad,v,selected):
    if (not isinstance(v,list) or len(v)!=len(costs) or any(type(x) is not int for x in v)
            or v[0] or type(selected) is not list):
        raise ValueError("malformed partition table")
    for s in range(1,len(costs)):
        if any(v[s]<costs[t]+v[s^t] for t in _parts(s) if bad[t]):
            raise ValueError("a partition inequality failed")
    mask=total=0
    for i in selected:
        if type(i) is not int or not 0<i<len(costs) or i&mask or not bad[i]:
            raise ValueError("invalid example partition")
        mask|=i
        total+=costs[i]
    if mask!=len(costs)-1 or total!=v[-1]:
        raise ValueError("the combinatorial upper bound is not attained in the relaxation")


def _near(box):
    return {k:min(max(Q(0),l),h) for k,(l,h) in box.items()}


def _upper(pos,box,scale):
    """A row-sum bound for the best guaranteed box score, not the best exclusion."""
    if (type(scale) is not list or len(scale)!=len(pos)
            or any(type(t) is not int or t<1 for t in scale)):
        raise ValueError("need a strictly positive scaling vector")
    m=_matrix(pos,_near(box))
    return max(sum(abs(x)*t for x,t in zip(row,scale,strict=True))/s
               for row,s in zip(m,scale,strict=True))


def _iterate(mat,seed,positive=False):
    """Rounded power search. Only the resulting integers enter the proof."""
    v=seed
    for _ in range(36):
        y=[sum(u*z for u,z in zip(row,v,strict=True)) for row in mat]
        top=max(map(abs,y))
        if not top:
            return seed
        w=[round(1000000*z/top) for z in y]
        if positive:
            w=[max(1,z) for z in w]
        if w==v:
            break
        v=w
    d=gcd(*v)
    first=next(t for t in v if t)
    return [x//d*(1 if first>0 else -1) for x in v]


def search(pos,box):
    """Offer vectors for the score. No optimality assumption enters a decision."""
    a=_matrix(pos,_near(box))
    mid=_matrix(pos,{k:(l+h)/2 for k,(l,h) in box.items()})
    one=[1]*len(pos)
    scale=_iterate([[abs(x) for x in r] for r in a],one,True)
    seeds=[one,[(-1)**i for i in range(len(pos))],[(-1)**i for i in pos],
           [1 if j==0 else 0 for j in range(len(pos))]]
    candidates=seeds+[_iterate(m,s) for m in (a,mid) for s in seeds]
    v=max(candidates,key=lambda x:_score(pos,x,box))
    # Refine against a corner where this particular probe is weakest.
    for _ in range(3):
        w=_iterate(_matrix(pos,_adverse(pos,v,box)),v)
        if _score(pos,w,box)<=_score(pos,v,box):
            break
        v=w
    return v,scale


def _adverse(pos,v,box):
    lags=_lags(pos,v)
    return {k:box[k][0 if w>0 else 1] for k,w in lags.items()}


def _box_upper(pos,a,box,scale,lower):
    # Any one allowed corner upper-bounds the guaranteed box score.
    m=_matrix(pos,_adverse(pos,a,box))
    best=_upper(pos,box,scale)
    for tick in (10**9,10**7,10**5):
        t=Q(int(lower*tick)+1,tick)
        if t<best and _psd([[t*(i==j)-x for j,x in enumerate(row)] for i,row in enumerate(m)]):
            best=t
            break
    return best


def window_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    pos,goal=_validate(data)
    box,proofs,combine=_harmonics(data,pos,supplied)
    if supplied is _MISSING:
        a,scale=search(pos,box)
    else:
        a,scale=supplied["weights"],supplied["scaling"]
        if (type(a) is not list or len(a)!=len(pos) or not any(a)
                or any(type(w) is not int for w in a)):
            raise ValueError("invalid probe weights")
    lower=_score(pos,a,box)
    upper=_box_upper(pos,a,box,scale,lower)
    if lower>upper:
        raise ArithmeticError("invalid box supremum")
    value=lower if combine is None else max(lower,combine(a))
    costs=_costs(a)
    bad=[True]+[not _good([pos[i] for i in _indices(t)],goal) for t in range(1,len(costs))]
    if supplied is _MISSING:
        v,partition=_potential(costs,bad)
    else:
        v,partition=supplied["table"],supplied["partition"]
    _prove(costs,bad,v,partition)
    denom=3*sum(x*x for x in a)
    null,full=Q(v[-1],denom),Q(costs[-1],denom)
    if value>full:
        raise ValueError("score above the physical bound, audit normalization and uncertainties")
    if full<null:
        raise ArithmeticError("invalid shape comparison")
    fraction=max(Q(0),value-null)/(full-null) if full>null else Q(0)
    flat=[(-1)**i for i in range(len(pos))]
    r=dict(kind=data["kind"],source=data["source"],positions=pos,goal=goal,columns=data["columns"],
           input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
           status="excluded" if fraction else "unresolved",
           claim="no factor satisfies the full target on any translated probe",
           weights=a,box_score_lower=str(lower),best_box_score_upper=str(upper),
           alternating_box_score_lower=str(_score(pos,flat,box)),
           window_score_lower=str(value),null_upper=str(null),unrestricted_upper=str(full),
           translated_window_fraction_lower=str(fraction),fraction_display=down(fraction,8),
           score_display=down(value,8),score_gap_upper_display=up(upper-lower,8),
           intervals={str(k):[str(u),str(v)] for k,(u,v) in box.items()},
           scaling=scale,partition=partition,table=v,lp=proofs)
    if supplied is not _MISSING and not same_json(r,supplied):
        raise ValueError("window certificate mismatch")
    return r
