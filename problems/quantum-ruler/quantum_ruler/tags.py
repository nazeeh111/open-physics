"""Location-specific echo tests with unknown repeat angles.

Assume a controlled decoder, two electron quadratures and a separate
repeatable nuclear rotation on each named site. See docs/tags.md.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json

from .geometry import down, up
from .matching import _ln_interval
from .plaquettes import sqrt_upper
from .spectra import _MISSING, _keys, bounds, number, require_report, same_json

# A uniform three-bit symbol chooses an exponent and a power of i. The
# sum of absolute filter coefficients is one, also after tensor products.
LEVELS=(0,1,1,2,2,3,3,4)
QUARTERS=(2,1,1,0,0,-1,-1,2)
ANALYZERS=("X","-Y","-X","Y")


def setting(symbols,signs,phase=0):
    """Compile independently drawn digits into an executable setting."""
    if (not isinstance(symbols,str) or not symbols or not set(symbols)<=set("01234567")
        or not isinstance(signs,str) or len(symbols)!=len(signs) or not set(signs)<=set("+-")
        or type(phase) is not int or not 0<=phase<4):
        raise ValueError("give one octal digit and one orientation per site, and phase 0 to 3")
    levels=[]
    for digit,sign in zip(symbols,signs,strict=True):
        i=int(digit)
        levels.append(LEVELS[i])
        phase+=QUARTERS[i]*(1 if sign=="+" else -1)
    return dict(repeats=levels,signed_electron_axis=ANALYZERS[phase%4])


def projected(score,count):
    """Lower bounds for every pure-state ensemble, including hidden spins."""
    if type(score) is not Q or not -1<=score<=1 or type(count) is not int or count<1:
        raise ValueError("need a physical score and a positive number of tagged nuclei")
    rows=[]
    size=count+1
    extent=1
    for k in range(2,size+1):
        cap=Q(1,2**(k-1))
        w=max(Q(0),(score-cap)/(1-cap))
        max_group=(size+k-2)//(k-1)
        if w:
            extent=max(extent,max_group)
        rows.append(dict(at_least_factors=k,ceiling=str(cap),excluded=bool(w),
                         weight_on_fewer_lower=down(w,10),implied_group_size_if_excluded=max_group))
    return dict(score_lower=down(score,10),all_joined="forced" if rows[0]["excluded"] else "unresolved",
                all_joined_weight_lower=rows[0]["weight_on_fewer_lower"],
                sites_in_one_factor_lower=extent,partitions=rows,
                scope="Among the named sites, including the electron. Their factor may contain other spins.")


def _penalty(n,risk):
    """Upper Hoeffding radius for independent signed outcomes bounded by one."""
    if type(n) is not int or n<=0 or type(risk) is not Q or not 0<risk<1:
        raise ValueError("invalid number of trials or tail risk")
    k=(risk.denominator//risk.numerator).bit_length()-1
    log_hi=k*_ln_interval(Q(2))[1]+_ln_interval(Q(1,2**k)/risk)[1]
    return sqrt_upper(2*log_hi/n)


def tag_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","normalization","electron",
                "nuclei","bias_upper","protocol","observations"),("per_repeat_errors",))
    if (data["schema"]!="qr-tags/1" or data["kind"] not in ("measurement","fit","simulation","design")
        or data["normalization"]!="local-repeats-controlled-echo"
        or not isinstance(data["nuclei"],list) or not data["nuclei"]
        or not all(isinstance(x,str) and x.strip() and x.strip()==x for x in
                   (data["source"],data["assumptions"],data["electron"],*data["nuclei"]))):
        raise ValueError("identify all sites and the controlled-echo assumptions")
    sites=[data["electron"],*data["nuclei"]]
    bias=number(data["bias_upper"])
    if len(sites)!=len(set(sites)) or not 0<=bias<=2:
        raise ValueError("need distinct sites and a score bias in [0,2]")
    obs=data["observations"]
    long=data["protocol"]=="long-echo"
    if long and "per_repeat_errors" not in data:
        raise ValueError("give an explicit per-physical-pulse error for the long echo")
    if "per_repeat_errors" in data:
        errors=data["per_repeat_errors"]
        if (not isinstance(errors,list) or len(errors)!=len(sites)-1
                or any(not 0<=number(x)<=1 for x in errors)):
            raise ValueError("one half diamond-distance cap per nuclear repeat needed")
        bias+=(48 if long else 4)*sum(map(number,errors))
    if data["protocol"]=="independent-random":
        _keys(obs,("trials","positive","risk","signs","phase"))
        n=obs["trials"]
        wins=obs["positive"]
        setting("0"*len(data["nuclei"]),obs["signs"],obs["phase"])
        radius=_penalty(n,number(obs["risk"]))
        if type(wins) is not int or not 0<=wins<=n:
            raise ValueError("invalid number of positive outcomes")
        value=Q(2*wins,n)-1
        lower=value-radius
        detail=dict(average=str(value),radius_upper=up(radius,12),
                    condition="Fixed phase and orientations, fresh independent settings and binary shots, no selection.")
    elif data["protocol"] in ("five-settings","long-echo"):
        if len(sites)!=2:
            raise ValueError("use this deterministic schedule only for one nucleus")
        def band(key):
            a,b=bounds(obs[key])
            if a<-1 or b>1:
                raise ValueError("each electron expectation is in [-1,1]")
            return a,b
        if long:
            _keys(obs,("X0","X8","X16","X24","X32","X40","X48","Y20","Y28"))
            plus=[band("X"+str(k)) for k in (8,24,40)]
            minus=[band("X"+str(k)) for k in (0,16,32,48)]
            x=tuple(sum(t[i] for t in plus)/6-sum(t[1-i] for t in minus)/8 for i in (0,1))
            b,d=band("Y20"),band("Y28")
        else:
            _keys(obs,("X0","Y1","X2","Y3","X4"))
            a,b,c,d,e=map(band,("X0","Y1","X2","Y3","X4"))
            x=((2*c[0]-a[1]-e[1])/4,(2*c[1]-a[0]-e[0])/4)
        y=((d[0]-b[1])/2,(d[1]-b[0])/2)
        def mag(t):
            return max(Q(0),t[0],-t[1])
        lower=(mag(x)+mag(y))/2
        detail=dict(even=list(map(str,x)),odd=list(map(str,y)),
                    condition="All expectation intervals hold simultaneously.")
    else:
        raise ValueError("unknown tag protocol")
    result=projected(max(Q(-1),lower-bias),len(sites)-1)
    result.update(kind=data["kind"],source=data["source"],sites=sites,
        protocol=data["protocol"],assumptions=data["assumptions"],bias_upper=str(bias),detail=detail,
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("tag certificate mismatch")
    return result
