"""A hidden spatial pattern tests a four-site factor with arbitrary readout.

Choose the sign and the balanced pattern independently, *after* state
preparation. Reveal the pattern only after the single parallel exposure.
Comparisons use rational squared amplitudes, never a fitted state.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
import json

from .extent import sqrt_lower, sqrt_ceiling
from .geometry import down, up
from .gradient import LABELS, _trials
from .spectra import _MISSING, _keys, number, require_report, same_json
from .tags import _penalty

DEFAULT=Q(3,11)
ORDER=("C6","14N","C1","C3")


def _cos(t):
    if type(t) is not Q or not 0<t or 3*t*t>=1:
        raise ValueError("use a positive rational tan(phase/2) below 1/sqrt(3)")
    return (1-t*t)/(1+t*t)


def _amplitudes(c):
    # Product, biseparable and unrestricted block overlaps, respectively.
    return ((1+c)**2/4,(1+c)*(1+2*c)/6,(1+2*c*c)/3)


def _prob(x,high=True):
    root=sqrt_ceiling if high else sqrt_lower
    return (1+root(1-x*x,22))/2


def ceilings(t=DEFAULT):
    c=_cos(t)
    product,bi,quantum=_amplitudes(c)
    return dict(tan_half_phase=str(t),cos_phase=str(c),
                product_cap=up(_prob(product),12),biseparable_cap=up(_prob(bi),12),
                all_probes_cap=up(_prob(quantum),12),dicke_success_floor=down(_prob(quantum,False),12),
                separation_floor=down(max(Q(0),_prob(quantum,False)-_prob(bi)),12))


def _derivative(c):
    a=(1+c)*(1+2*c)
    u=2+4*c*c
    return a*a*(3+4*c)**2*(36-u*u)-u*u*(8*c)**2*(36-a*a)


def optimum():
    """Unique stationary point that maximizes the ideal gap, as a cosine."""
    a,b=Q(1,2),Q(1)
    for _ in range(65):
        m=(a+b)/2
        if _derivative(m)>0:
            a=m
        else:
            b=m
    _,b0,u0=_amplitudes(a)
    _,b1,u1=_amplitudes(b)
    # Both optimal probabilities decrease as the cosine increases.
    return dict(cos_phase=[down(a,14),up(b,14)],
                separation=[down(_prob(u1,False)-_prob(b0),14),
                            up(_prob(u0)-_prob(b1,False),14)])


def analyzer(pattern,x,y,z,t=DEFAULT,sites=ORDER):
    """Compile the last steps of an ideal adaptive four-local readout.

    x,y are the first two ±1 results. z is the next result, obtained
    after rotating both remaining qubits. The final outcome is the guess.
    """
    if (pattern not in LABELS or any(type(u) is not int or u not in (-1,1) for u in (x,y,z))
        or type(sites) not in (list,tuple) or len(sites)!=4
        or not all(isinstance(i,str) and i.strip() and i.strip()==i for i in sites) or len(set(sites))!=4):
        raise ValueError("use a balanced pattern, three signs and four distinct sites")
    c=_cos(t)
    p,q=[s for s,h in zip(sites,pattern,strict=True) if h=="+"]
    r,u=[s for s,h in zip(sites,pattern,strict=True) if h=="-"]
    return dict(first_X=p,second_Y=q,rotate_both=[r,u],
                diagonal_first_element=f"({x} + ({y})i)/sqrt(2)",diagonal_second_element="1",
                third_Y=r,last=u,final_axis_unnormalized=[str(-z*c),"-sqrt(2)","0"],
                prediction="Return the last binary outcome as the sign guess.")


def plan(t=DEFAULT,visibility=Q(".98"),channel=Q(".001"),loss=Q(".001"),
         risk=Q(".01"),miss=Q(".05")):
    """Prospective Dicke mixture, with all non-coherent terms diagonal."""
    if (any(type(x) is not Q or not 0<=x<=1 for x in (visibility,channel,loss))
        or any(type(k) is not Q or not 0<k<1 for k in (risk,miss))):
        raise ValueError("use probabilities in [0,1] and risks strictly between zero and one")
    c=_cos(t)
    _,b,d=_amplitudes(c)
    floor=max(Q(0),Q(1,2)+visibility*(_prob(d,False)-Q(1,2))-channel-loss)
    ceiling=min(Q(1),_prob(b)+channel)
    delta=floor-ceiling
    info=dict(**ceilings(t),visibility=str(visibility),channel_distance=str(channel),
              decision_loss=str(loss),risk=str(risk),miss=str(miss),trials=None,
              design_success_floor=down(floor,12),corrected_biseparable_cap=up(ceiling,12))
    n,meta=_trials(delta,risk,miss,1)
    info.update(trials=n,**meta)
    return info


def _exceeds(p,q):
    """Strictly beats (1 + sqrt(1 - q^2))/2. No rounded radicals."""
    return p>Q(1,2) and (2*p-1)**2+q*q>1


def _first_count(n,offset,q):
    if not _exceeds(1-offset,q):
        return None
    lo,hi=0,n
    while hi-lo>1:
        mid=(lo+hi)//2
        if _exceeds(Q(mid,n)-offset,q):
            hi=mid
        else:
            lo=mid
    return hi


def infer(wins,n,risk,channel,t=DEFAULT):
    if (type(wins) is not int or type(n) is not int or not 0<=wins<=n or n<1
        or type(risk) is not Q or not 0<risk<1 or type(channel) is not Q or not 0<=channel<=1):
        raise ValueError("use correct sign count, fixed trial count, risk and channel bound")
    c=_cos(t)
    product,bi,quantum=_amplitudes(c)
    radius=_penalty(n,risk)/2
    score=max(Q(0),Q(wins,n)-radius)
    corrected=max(Q(1,2),score-channel)
    b=_prob(bi)
    weight=Q(0)
    two_up=Q(0)
    inconsistent=_exceeds(corrected,quantum)
    joined=_exceeds(corrected,bi)
    start=_first_count(n,radius+channel,bi)
    conflict=_first_count(n,radius+channel,quantum)
    if start is not None and start==conflict:
        start=None
    if not inconsistent:
        z=2*corrected-1
        # Rationalize small differences before enclosing the positive sums.
        if joined:
            num=(z*z+bi*bi-1)*(sqrt_lower(1-quantum**2,22)+sqrt_lower(1-bi**2,22))
            den=(z+sqrt_ceiling(1-bi**2,22))*(bi**2-quantum**2)
            weight=num/den
        v=sqrt_ceiling(1-z*z,22)
        two_up=max(Q(0),(c*c+z*z-1)/((c+v)*(c-quantum)))
        if not (0<=weight<=1 and 0<=two_up<=1):
            raise ArithmeticError("nonphysical population or weight")
    return dict(**ceilings(t),trials=n,correct=wins,mean_lower=down(score,12),
        channel_distance=str(channel),risk=str(risk),corrected_biseparable_cap=up(min(Q(1),b+channel),12),
        status=("inconsistent" if inconsistent else "four joined" if joined
                else "beats product" if _exceeds(corrected,product) else "unresolved"),
        joined_weight_lower=None if inconsistent else down(weight,10),
        two_up_population_lower=None if inconsistent else down(two_up,10),
        wins_to_exclude_biseparable=start,wins_inconsistent_from=conflict)


def blind_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","source","kind","assumptions","normalization","sites","risk","trials","correct",
                "channel_distance","tan_half_phase"))
    if (data["schema"]!="qr-blind/1" or data["kind"] not in ("design","simulation","measurement")
        or data["normalization"]!="one-exposure-late-pattern" or not isinstance(data["sites"],list)
        or not all(isinstance(data[k],str) and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("identify sites and the hidden-pattern protocol")
    t=number(data["tan_half_phase"])
    analyzer(LABELS[0],1,1,1,t,data["sites"])
    result=infer(data["correct"],data["trials"],number(data["risk"]),number(data["channel_distance"]),t)
    result.update(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
        sites=data["sites"],scope="Mean over trials. A common factor may include ancillas. A reduced-state claim requires independence of all decoder side information, including classical labels.",
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("hidden-pattern report mismatch")
    return result


def quartet_designs():
    """Compare all 15 choices under the wide, 113-edge lattice hypothesis.

    Unit costs are normalized by the actual quarter-cell step. A common
    lattice rescaling leaves the comparison unchanged.
    """
    from . import isotope as iso
    rows=iso.project(iso.proof()["cases"]["wide"])
    results=[]
    for ids in combinations(range(6),4):
        sites=[iso.CORE[i] for i in ids]
        slopes=[iso.tetra([row[i] for i in ids])[1] for row in rows]
        item=dict(sites=sites,flat_possible=not all(slopes),patterns=[],worst_norm_squared=None)
        if all(slopes):
            maxima=[]
            for j,label in enumerate(LABELS):
                vals=[sum(x*x for x in u[j]) for u in slopes]
                high=max(vals)
                maxima.append(high)
                item["patterns"].append(dict(pattern=label,worst_norm_squared=str(high),
                    slope_upper_per_nm=up(sqrt_ceiling(high,16)/iso.STEP,8),example=vals.index(high)))
            item["worst_norm_squared"]=str(max(maxima))
        results.append(item)
    best=min(Q(t["worst_norm_squared"]) for t in results if not t["flat_possible"])
    first=[t["sites"] for t in results if t["worst_norm_squared"]==str(best)]
    return dict(profile="wide",objective="minimum worst norm over three slopes and all tuples",
                minimized_sites=first,quartets=results)


def study():
    return dict(kind="prospective hidden-pattern discrimination",sites=list(ORDER),
                geometry=quartet_designs(),design=plan(),ideal=plan(visibility=Q(1),channel=Q(0),loss=Q(0)),optimum=optimum(),
                grid=[ceilings(Q(i,100)) for i in range(1,58)])
