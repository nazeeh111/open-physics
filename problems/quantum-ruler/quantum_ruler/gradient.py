"""One-use binary discrimination of balanced four-site phase patterns.

The input state is constrained only by an overlap. All trig functions
and probability bounds used for decisions have rational enclosures.
"""
from fractions import Fraction as Q
from hashlib import sha256
from functools import lru_cache
import json

from . import isotope
from .extent import sqrt_ceiling
from .geometry import down, up
from .spectra import _MISSING, _keys, number, require_report, same_json
from .tags import _penalty

LABELS=("++--","+-+-","+--+")
PI_LO=Q("3.141592653589793238")


@lru_cache(256)
def _trig(x,cosine=False):
    """Enclose sin or cos on [0,pi/2] by two alternating truncations."""
    if not isinstance(x,Q) or not 0<=x<=PI_LO/2:
        raise ValueError("phase outside the certified first quadrant")
    start=0 if cosine else 1
    term=total=Q(1) if cosine else x
    for k in range(1,17):
        n=2*k+start
        term*=-x*x/(n*(n-1))
        total+=term
        if k==15:
            lower=total
    return max(Q(0),Q(down(lower,19))),min(Q(1),Q(up(total,19)))


def setting(pattern,k):
    """Known pattern and fresh independent uniform setting k in {0,...,4}."""
    if pattern not in LABELS or type(k) is not int or k not in range(5):
        raise ValueError("use ++--, +-+- or +--+ and an integer k in [0,4]")
    return dict(pattern=pattern,flip_before_and_after=[s for s,h in zip(("C5","C2","C6","14N"),pattern,strict=True) if h=="-"],
                equatorial_angle_in_pi=str(Q(2*k+1,10)),multiply_parity_by=(-1)**k)


def guess(k,outcomes):
    """Convert five binary local outcomes to a sign without seeing the secret."""
    if type(k) is not int or k not in range(5) or not isinstance(outcomes,(list,tuple)) or len(outcomes)!=5:
        raise ValueError("need a setting and five binary outcomes")
    result=(-1)**k
    for value in outcomes:
        if type(value) is not int or value not in (-1,1):
            raise ValueError("local outcomes must be ±1")
        result*=value
    return result


def _response(g,phase,err,offset,loss,channel=Q(0)):
    if any(type(x) is not Q or x<0 for x in (g,phase,err,offset,loss,channel)):
        raise ValueError("use nonnegative rational bounds")
    if g>1 or loss>1 or channel>1 or err>phase or phase+err>PI_LO/4 or offset>PI_LO/2:
        raise ValueError("need phase ± error in [0,pi/4], offset <= pi/2, bias, channel cap and overlap in [0,1]")
    low=(phase-err)/2
    high=(phase+err)/2
    c=max(Q(0),2*g-1)
    # Unknown common Ramsey phase in [-offset,offset] rotates the
    # coherence vector in the unit disk. With no positive certified
    # response, plan independent guesses. Losses still count.
    vis=max(Q(0),c*_trig(offset,True)[0]-sqrt_ceiling(1-c*c,20)*_trig(offset)[1])
    sinlo=_trig(4*low)[0]
    sinhi=_trig(4*high)[1]
    gain=vis*sinlo/2-loss-channel
    certified=max(Q(0),Q(1,2)+gain)
    # Unrestricted measurement on independent sensors, including local
    # ancillas. Each sensor sees a relative rotation of at most 2*high.
    sep=(1+sqrt_ceiling(1-_trig(high,True)[0]**8,20))/2
    # The channel error is charged to *both* strategies. It is a uniform
    # trace-distance bound on sign-conditioned outputs, including leakage.
    sep=min(Q(1),sep+channel)
    bi=min(Q(1),Q(1,2)+sinhi/4+loss+channel)
    all_states=min(Q(1),Q(1,2)+sinhi/2+loss+channel)
    return certified,sep,bi,all_states,vis


def contrast(g,phase=Q(".29"),err=Q(0),offset=Q(0),loss=Q(0),channel=Q(0)):
    """One known pattern. The binary sign is hidden at state preparation."""
    p,s,b,a,v=_response(g,phase,err,offset,loss,channel)
    return dict(overlap_min=str(g),phase_rad=str(phase),separation_error_rad=str(err),
        offset_cap_rad=str(offset),readout_bias=str(loss),channel_distance=str(channel),
        usable_visibility=down(v,11),strategy="parity" if v>0 else "independent guess",
        success_floor=down(p,11),product_cap=up(s,11),
        biseparable_parity_cap=up(b,11),quantum_parity_cap=up(a,11),
        guaranteed_gain=down(max(Q(0),p-s),11),advantage=p>s,
        scope="One specified scalar contrast per preparation, four equalized sensors, electron idle during exposure.")


def optimum(g):
    """Bracket the optimal tan(phase/2) and the ideal worst-case advantage.

    A homogeneous-field offset cancels. No readout or phase errors in this
    optimization. For g <= 3/4 a positive advantage is not guaranteed.
    """
    if type(g) is not Q or not 0<=g<=1:
        raise ValueError("need a fidelity in [0,1]")
    c=2*g-1
    if c<=Q(1,2):
        return dict(advantage=False,tan_half_phase=None,gain=["0","0"])
    def derivative_positive(u):
        t=u*u
        q=1-6*t+t*t
        return q>0 and c*c*q*q*(4+6*t+4*t*t+t**3)>1
    lo,hi=Q(0),Q(1,2)
    for _ in range(56):
        u=(lo+hi)/2
        if derivative_positive(u):
            lo=u
        else:
            hi=u
    if hi*hi+2*hi>=1:
        raise ArithmeticError("first-lobe optimum not bracketed")
    def advantage(x,y):
        return (c*4*x*(1-x*x)/(1+x*x)**2-sqrt_ceiling(1-1/(1+y*y)**4,20))/2
    lower=advantage(lo,lo)
    upper=advantage(hi,lo)+Q(1,10**20)
    return dict(advantage=True,tan_half_phase=[down(lo,14),up(hi,14)],
                gain=[down(max(Q(0),lower),13),up(upper,13)])


def _trials(margin,risk,miss,family):
    """Conservative sufficient count for both lower and upper failures.

    The decision risk also bounds inconsistent results when the model
    holds. Spend at most half the miss budget on those results. An
    upward rounding of each penalty costs less than 1e-12 before halving.
    """
    alpha=min(risk,miss/2)
    tail=miss-alpha
    meta=dict(decision_risk=str(alpha),low_score_risk=str(tail))
    eps=Q(1,10**12)
    if margin<=eps:
        reason="no positive margin" if margin<=0 else "margin below planning precision"
        return None,dict(**meta,reason=reason)
    def radii(n):
        return sum(_penalty(n,k/family)/2 for k in (alpha,tail))
    count=int((radii(1)/(margin-eps))**2)+1
    if radii(count)>=margin:
        raise ArithmeticError("rounding exceeded the radius budget")
    return count,meta


def sample_plan(phase,err,offset,loss,g,risk=Q(".01"),miss=Q(".05"),*,channel=Q(0)):
    """Conservative fixed trial budget for three tests, all three to clear.

    Against the unrestricted fully separable strategy and against the
    biseparable ceiling under trusted parity readout. No stopping on success.
    """
    p,s,b,_,_=_response(g,phase,err,offset,loss,channel)
    if any(type(k) is not Q or not 0<k<1 for k in (risk,miss)):
        raise ValueError("risk and miss budgets must lie strictly in (0,1)")
    margin=p-max(s,b)
    out=dict(family_risk=str(risk),family_miss=str(miss),patterns=len(LABELS),shots_each=None)
    count,meta=_trials(margin,risk,miss,len(LABELS))
    out.update(**meta,shots_each=count,shots_total=len(LABELS)*count if count else None)
    return out


def infer(wins,n,risk,phase,err,loss,*,family=3,channel=Q(0)):
    """One-sided bound for a score, without using a promised GHZ overlap."""
    if (type(wins) is not int or type(n) is not int or not 0<=wins<=n or n<1
        or type(family) is not int or family<1 or type(risk) is not Q or not 0<risk<1):
        raise ValueError("expected integer successes and trials, and family risk in (0,1)")
    _,s,b,a,_=_response(Q(0),phase,err,Q(0),loss,channel)
    radius=_penalty(n,risk/family)/2
    lower=max(Q(0),Q(wins,n)-radius)
    if lower>a:
        raise ValueError("incompatible with even the unrestricted parity ceiling at this risk")
    # This conversion uses the direct identity with the highest-order
    # coherence. Neither overlap data nor knowledge of the baseline is used.
    weight=Q(0)
    if lower>b:
        # A bias cap may constrain only the ensemble mean. Do not clip
        # the pure-state endpoint before subtracting the biseparable one.
        weight=(lower-b)/(_trig(2*(phase+err))[1]/4)
        if weight>1:
            raise ArithmeticError("invalid genuine weight")
    cap=max(s,b)
    first=int(n*(cap+radius))+1
    last=min(n,int(n*(a+radius)))
    return dict(trials=n,correct=wins,probability_lower=down(lower,10),
        separable_input_cap=up(s,10),trusted_parity_biseparable_cap=up(b,10),
        beats_separable=lower>s,excludes_biseparable_with_parity=lower>b,
        genuine_weight_lower_with_parity=down(weight,10),
        wins_to_clear_both=first if first<=last else None,
        most_wins_clearing_both=last if first<=last else None)


def challenge_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","source","kind","assumptions","normalization","pattern_order","records",
                "phase_rad","separation_error_rad","readout_bias","family_risk","channel_distance"))
    if (data["schema"]!="qr-challenge/1" or data["kind"] not in ("measurement","simulation","design")
        or data["normalization"]!="four-local-phases-blind-parity" or data["pattern_order"]!=list(LABELS)
        or not all(isinstance(data[k],str) and data[k].strip() for k in ("source","assumptions"))
        or not isinstance(data["records"],list) or len(data["records"])!=len(LABELS)):
        raise ValueError("use three predeclared balanced contrasts and their joint error assumptions")
    t,e,b,risk=[number(data[k]) for k in ("phase_rad","separation_error_rad","readout_bias","family_risk")]
    channel=number(data["channel_distance"])
    rows={}
    for row,label in zip(data["records"],LABELS,strict=True):
        _keys(row,("pattern","correct","trials"))
        if row["pattern"]!=label:
            raise ValueError("wrong acquisition order or duplicate contrast")
        rows[label]=infer(row["correct"],row["trials"],risk,t,e,b,channel=channel)
    result=dict(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
        family_risk=str(risk),channel_distance=str(channel),results=rows,
        all_beat_product=all(x["beats_separable"] for x in rows.values()),
        all_exclude_biseparable_if_parity=all(x["excludes_biseparable_with_parity"] for x in rows.values()),
        scope="Per-pattern mean performance. Genuine weight assumes calibrated five-qubit parity. No position inference from scores alone.",
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("phase challenge report mismatch")
    return result


def study():
    g=isotope.fidelity(5)
    phase=Q(".29")
    grid=[]
    for key,e,b,r in [("ideal","0","0","0"),("fine",".002",".001",".001"),("stress",".01",".01",".005")]:
        err,loss,channel=Q(e),Q(b),Q(r)
        offset=err*2
        ts=[Q(i,100) for i in range(1,76)]
        grid.append(dict(name=key,rows=[contrast(g,t,err,offset,loss,channel) for t in ts],
                        plan=sample_plan(phase,err,offset,loss,g,channel=channel)))
    return dict(kind="proposed discrimination task",sites=["C5","C2","C6","14N"],
                idle="electron",ideal_optimum=optimum(g),design=contrast(g),
                ideal_sign_labelled_fisher_ratio=down(4*(2*g-1)**2,10),
                patterns=list(LABELS),grid=grid)
