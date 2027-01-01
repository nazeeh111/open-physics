"""What a single electron measurement can and cannot resolve.

Echo readout from one archived detector scan, a constructive ambiguity,
and a two-axis follow-up. No tomography of the source experiment is assumed.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
import json

from .counts import _tail, poisson_window
from .geometry import DATA, down, up
from .plaquettes import sqrt_upper
from .spectra import _MISSING, _keys, bounds, number, require_report, same_json

OBS=json.loads((DATA/"echo.json").read_text())


def _distribution(i):
    """Expected counts per 100,000 exposures, enclosed in exact intervals."""
    m=OBS["example_means_per_100000"]
    bright,dark=m["bright"],m["dark"]
    if i<2:
        v=Q((bright,dark)[i])
        return v,v
    a,b=m["cosine_loss"],m["sine_loss"]
    k=(i-2)%8
    coef=(-a,-a-b,-b,a-b,a,a+b,b,b-a)[k]
    root=sqrt_upper(Q(1,2))
    levels=(Q(1),Q(1)) if k%2==0 else (root-Q(1,10**12),root)
    pair=[Q(bright+dark,2)+coef*t for t in levels]
    return min(pair),max(pair)


def _check_counts(shots,counts,t):
    if not len(shots)==len(counts)==len(OBS["lines"]):
        raise ValueError("missing measurement lines")
    rows=[]
    for i,(n,y) in enumerate(zip(shots,counts,strict=True)):
        mu,v=[p*n/100000 for p in _distribution(i)]
        low,high=poisson_window(y,t)
        if not 0<low<=mu<=v<=high:
            raise ArithmeticError("example outside simultaneous Poisson bands")
        z=max(abs(mu-y),abs(v-y))/mu
        residual=sqrt_upper(z*z*mu)
        rows.append(dict(line=OBS["lines"][i],exposures=n,photons=y,window=[low,high],
                         candidate_mean=[down(mu,6),up(v,6)],residual_upper=up(residual,6)))
    return rows


def _contrast(shots,counts):
    # The even filter is symmetric about line index 12 of the phase scan.
    # The last zero line has three fewer recorded exposures. It must
    # retain the same filter weight as the other three troughs.
    indices=(slice(0,1),slice(1,2),slice(6,None,8),slice(2,-1,8),slice(-1,None))
    y=[sum(counts[s]) for s in indices]
    n=[sum(shots[s]) for s in indices]
    rates=[Q(a,b) for a,b in zip(y,n,strict=True)]
    plug=(rates[2]-(3*rates[3]+rates[4])/4)/(rates[0]-rates[1])
    target=Q(".48")
    weights=(-target,target,Q(1),-Q(3,4),-Q(1,4))
    factors=[1+Q(1,25)*w*100000/e for w,e in zip(weights,n,strict=True)]
    def log_lower(x):
        u=x-1
        if abs(u)>=1:
            raise ValueError("log outside checked interval")
        return u-u*u/2+u**3/3-u**4/4-abs(u)**5/(5*(1-abs(u)))
    log_e=sum(k*log_lower(f) for k,f in zip(y,factors,strict=True))
    # E has expectation <=1 if the true signed mean contrast is <=0.48.
    if log_e<=7 or sum(Q(7**i,factorial(i)) for i in range(32))<=1024:
        raise ArithmeticError("specified contrast does not pass this comparison")
    return dict(order=["bright","dark","nominal pi","first three nominal zeros","last nominal zero"],
                photons=y,exposures=n,raw_ratio=str(plug),point=down(plug,9),
                factors=list(map(str,factors)),log_e_lower=down(log_e,8),
                checked_threshold=str(target),fixed_test_tail_upper="1/1024",
                qualification="Retrospective. Requires independent Poisson sums and positive reference gap. No selection-adjusted claim.")


def study():
    totals=OBS["photons_by_sweep"]
    reps=OBS["repetitions_by_sweep"]
    n=len(OBS["lines"])
    def shots(k,missing):
        return [k]*(n-1)+[k-missing]
    y=list(map(sum,zip(*totals,strict=True)))
    pooled=shots(sum(reps),len(reps))
    risk=Q(1,20)
    group_t=_tail(n,risk)
    t=_tail(n*len(reps),risk)
    blocks=[_check_counts(shots(r,1),c,t) for r,c in zip(reps,totals,strict=True)]
    rows=_check_counts(pooled,y,group_t)
    for r in rows:
        r["scaled_point"]=down((Q(r["photons"]*100000,r["exposures"])-y[1])/(y[0]-y[1]),6)
    m=OBS["example_means_per_100000"]
    scale=Q(m["bright"]-m["dark"],2)
    u,v=m["cosine_loss"]/scale,-m["sine_loss"]/scale
    if not 0<u*u+v*v<1:
        raise ArithmeticError("invalid nuclear Bloch vector")
    return dict(kind="archived photon scan",source=OBS,photons=sum(y),
          available_intervals=sum(pooled),missing_intervals=len(reps),lines=rows,
          max_standardized_residual_upper=max((r["residual_upper"] for r in rows),key=Q),
          separate_segment_residual_upper=max((r["residual_upper"] for b in blocks for r in b),key=Q),
          pooled_tail=group_t,separate_tail=t,risk_per_family=str(risk),
          candidate=dict(YX=str(u),YY=str(v),YZ_squared=str(1-u*u-v*v),
                         matched_states=["separable mixture","maximally entangled pure state"]),
          scope="Ideal controlled decoder, nuclear phase encoding and one electron analysis axis. Scan alone.",
          status="unresolved",contrast=_contrast(pooled,y))


def pair_test(a,b,e=Q(0),n=Q(0)):
    """Two positive product-correlation floors and local axis overlap caps."""
    if any(type(x) is not Q or not 0<=x<=1 for x in (a,b,e,n)):
        raise ValueError("use rational magnitudes in [0,1]")
    cap=sqrt_upper((1+e)*(1+n))
    w=max(Q(0),(a+b-cap)/(2-cap)) if cap<2 else Q(0)
    return dict(status="excluded" if w else "unresolved",
                sum_lower=str(a+b),separable_ceiling=up(cap,12),
                entangled_weight_lower=down(w,10),orthogonal_sharp=not e and not n,
                second_must_exceed=up(cap-a,12))


def echo_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","normalization","assumptions",
                "first","second","electron_overlap","nuclear_overlap"))
    if (data["schema"]!="qr-echo/1" or data["kind"] not in ("measurement","fit","simulation","design")
        or data["normalization"]!="same-state-two-pauli-products"
        or not all(isinstance(data[k],str) and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("need two Pauli correlations on the same spin pair")
    def magnitude(domain):
        x,y=bounds(domain)
        if x<-1 or y>1:
            raise ValueError("invalid Pauli range")
        return max(Q(0),x,-y)
    result=pair_test(magnitude(data["first"]),magnitude(data["second"]),
                     number(data["electron_overlap"]),number(data["nuclear_overlap"]))
    result.update(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
                  claim="separability of the addressed electron and nucleus before the decoder",
                  input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("two-axis certificate mismatch")
    return result
