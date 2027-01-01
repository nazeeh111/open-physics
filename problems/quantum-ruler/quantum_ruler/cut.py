"""How many spins must one factor contain on EACH side of a cut?

The observation uses matched difference and sum measurements. The two
sides may be chains, layers, sublattices or any prescribed sets of spins.
See paper/cut.tex. The integer bound is sharp without a total-size cap.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil
import json

from .geometry import down, up
from .parity import parity_report
from .spectra import _MISSING, _keys, number, require_report, same_json, thermal_floor


def ceiling(k,axes):
    """Sharp supremum of Fisher difference minus static sum in per-spin units."""
    if type(k) is not int or k<0 or type(axes) is not int or axes not in (1,2,3):
        raise ValueError("use an integer side limit and one to three orthogonal axes")
    if axes==1:
        return Q(4*k)
    if axes==2:
        return Q(2*k)
    return Q(2) if k==1 else Q(4*k,3)


def invert(lower,axes):
    if type(lower) is not Q:
        raise ValueError("exact contrast required")
    ceiling(0,axes)
    if lower<=0:
        return 0
    if axes==3 and lower<=2:
        return 1
    return ceil(axes*lower/4)


def _scale(v):
    if not isinstance(v,dict) or type(v.get("mode")) is not str:
        raise ValueError("declare calibration mode")
    if not isinstance(v.get("evidence"),str) or not v["evidence"].strip():
        raise ValueError("identify the calibration and its coverage assumptions")
    mode=v["mode"]
    if mode=="relative":
        _keys(v,("mode","evidence"))
        return None
    if mode=="absolute":
        _keys(v,("mode","evidence","physical_per_unit_lower"))
        x=number(v["physical_per_unit_lower"])
    elif mode=="period":
        _keys(v,("mode","evidence","full_period_sum_upper"))
        y=number(v["full_period_sum_upper"])
        if y<=0:
            raise ValueError("upper bound on the full sum must be positive")
        x=1/(2*y)
    else:
        raise ValueError("choose relative, absolute or period calibration")
    if x<=0:
        raise ValueError("positive calibration bound required")
    return x


def report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","sides","axes","matched_kernel","calibration","spectrum"))
    s=data["spectrum"]
    names=data["sides"]
    p=data["axes"]
    ceiling(0,p)
    if (data["schema"]!="qr-cut/1" or not isinstance(s,dict) or s.get("schema")!="qr-parity/1" or
        type(names) is not list or len(names)!=2 or
        not all(type(x) is str and x.strip() for x in names+[data["matched_kernel"]]) or
        names[0].strip()==names[1].strip()):
        raise ValueError("specify two distinct sides and a matched, normalized kernel")
    scale=_scale(data["calibration"])
    if supplied is _MISSING:
        sub=parity_report(s)
    else:
        sub=parity_report(s,supplied.get("parity"))
    out=dict(schema=data["schema"],kind=s["kind"],source=s["source"],axes=p,sides=names,
             input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
             scale_lower=None if scale is None else str(scale),parity=sub,
             status=sub["status"],each_side_lower=None,total_in_same_factor_lower=None,
             scope="If positive, the bound counts sites in the same factor on both sides in a positive part of every decomposition. No specific pair is identified.")
    if sub["status"]!="inconsistent":
        signed=number(sub["contrast_lower"]) if sub["contrast_lower"] is not None else None
        delta=4*scale*signed if scale is not None and signed is not None and signed>0 else None
        # Multiplying a negative contrast by a lower gain would be unsafe.
        b=invert(delta,p) if delta is not None else int(sub["status"]=="excluded")
        out.update(each_side_lower=b,total_in_same_factor_lower=2*b,
                   normalized_positive_contrast_lower=down(delta,10) if delta else None,
                   first_unexcluded_ceiling=str(ceiling(b,p)))
        if b and delta is not None:
            out.update(excluded_ceiling=str(ceiling(b-1,p)),
                       clearance_lower=down(delta-ceiling(b-1,p),10))
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("cut report mismatch")
    return out


def target(temp,energy,even_over_period,tail,k,axes):
    """Strict odd/period threshold for excluding at most k spins on the smaller side."""
    if not all(type(z) is Q and z>=0 for z in (temp,energy,even_over_period,tail)):
        raise ValueError("use nonnegative exact allowances")
    f=thermal_floor(energy,temp)
    if not f:
        raise ValueError("need positive thermal sensitivity")
    return (ceiling(k,axes)/2+(1+tail)*even_over_period)/f


def control(a,t):
    """2a spins. Maximal spin on each side, coupled to a singlet, plus white noise."""
    if type(a) is not int or not 1<=a<=2048 or type(t) is not Q or not 0<t<1:
        raise ValueError("use 1 to 2048 sites per side and a strict mixture")
    r=(1-t)/(4**a)
    high=Q(a+2,6)*(t+2*r)
    even=(1-t)/4
    delta=4*high*(t/(t+2*r))**2-4*even
    cross=t*Q(a+2,4*a)
    return dict(sites_per_side=a,white_weight=str(1-t),boltzmann_ratio=str((t+r)/r),
                high_odd_mass=str(high),even_static_mass=str(even),
                contrast_lower=down(delta,10),each_side_lower=invert(delta,3),
                opposite_negative_dot=str(cross),all_pairs_separable=cross<=Q(1,4))


def example():
    return dict(schema="qr-cut/1",axes=3,sides=["A","B"],
        matched_kernel="Zero chain momentum. Matched spin trace and opposite-momentum average. Mass per spin, normalized momentum kernel.",
        calibration=dict(mode="period",full_period_sum_upper=500,
            evidence="Full reciprocal-period average of both channels. The simulation has common gain 1000 table units per physical unit."),
        spectrum=dict(schema="qr-parity/1",kind="simulation",
            source="28 spins. Each 14-spin side has spin seven in the pure singlet component. Add two thirds white noise. See paper/cut.tex.",
            state="spin-gibbs",coherence_cap=0,
            coherence_justification="Leg exchange symmetry and separate ideal parity measurements.",
            channel_units="common-symmetrized",min_abs_E_meV=".48",temperature_upper_K=".30",
            even_tail_ratio_cap=".05",observations=[
                dict(id="odd",bounds=[880,910],response=dict(odd=[1,1],even=[0,0])),
                dict(id="even",bounds=[160,172],response=dict(odd=[0,0],even=[1,1]))]))


def marginal_limit(a):
    """Guaranteed fully separable marginals when the singlet weight is 1/3."""
    if type(a) is not int or a<2:
        raise ValueError("at least two sites on each side required")
    # A single separable preparation works through order three.
    k=3
    while k+1<=a:
        r=k+1
        if r*r*2**(r+1)*(4**r-1)>4*(a+1-r)**2:
            break
        k=r
    return k


def hiding(m):
    """The two equal-time states match all marginals through order three."""
    if type(m) is not int or not 2<=m<=341:
        raise ValueError("this table uses m=2 to 341")
    a=6*m+2
    out=control(a,Q(1,3))
    # X is the sum of side Casimirs. W = X[J^2-2X/(a+2)].
    x=Q(a*(a+2),2)
    white=Q(a,a+2)*(3*a*a-Q(3*a,4))
    w=(-2*x*x/(a+2)+2*white)/3
    if w!=-Q(a*a*(a-1)*(a-7),6*(a+2)) or w>=0 or out["each_side_lower"]!=m+1:
        raise ArithmeticError("static or dynamic control failed")
    return dict(sites_per_side=a,each_side_lower=m+1,contrast_lower=out["contrast_lower"],
                common_separable_through=3,separable_marginals_through=marginal_limit(a),
                fourth_order_witness=str(w))


def study():
    d=example()
    cases=[]
    for p in (1,2,3):
        for k in range(6):
            for temp in (".07",".50","1.50"):
                x=target(Q(temp),Q(".25"),Q(".20"),Q(".20"),k,p)
                cases.append(dict(axes=p,k=k,temp=temp,odd_over_period_exceed=up(x,6)))
    return dict(input=d,result=report(d),control=control(14,Q(1,3)),design=cases,
                family=[hiding(m) for m in (2,3,5,10,20,32,50,100,200,341)])
