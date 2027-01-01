"""The distinction between exact support and visibility in a uniform field.

For the isotropic DIMPY ladder, a finite tapered spin filter turns a
zero-field energy certificate into a statement in the bulk at any finite
field and strictly positive temperature. No filter was applied in a lab.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json
from math import ceil,floor

from . import geometry as g
from .bridges import KB_LO
from .extent import sqrt_ceiling
from .matching import _ln_interval
from .spectra import KB_UP, _keys, _MISSING, number, require_report, same_json

ZERO=Q(0)
ONE=Q(1)
SOURCE=json.loads((g.DATA/"sweep.json").read_text())
EXCHANGES=json.loads((g.DATA/"inputs.json").read_text())["dimpy"]
MU0,MU1=map(Q,SOURCE["a_axis"]["mu_B_meV_per_T"])
G0,G1=map(Q,SOURCE["a_axis"]["esr_g"])
J0,J1=map(Q,EXCHANGES["leg_meV"])
R1=Q(EXCHANGES["rung_meV"][1])
LOG10_LO=3*_ln_interval(Q(2))[0]+_ln_interval(Q(5,4))[0]
LOG10_HI=3*_ln_interval(Q(2))[1]+_ln_interval(Q(5,4))[1]


def _guard():
    if (J0,J1,R1,Q(EXCHANGES["rung_meV"][0]))!=(Q("1.36"),Q("1.48"),Q(".84"),Q(".80")):
        raise ValueError("recalibrate the energy comparison for this exchange box")


def _gamma(length):
    gap,end,short=g.cost_floor()
    return 1/gap+(2*max(8,length-1)/(end+short) if length>1 else ZERO)


@lru_cache(maxsize=128)
def _cold(t):
    return g.energy_excess(t)


def _cost(v,length):
    """Upper bound on length * (cosh(v/(2 length))-1)."""
    a=(v/(2*length))**2
    if a>1:
        raise ArithmeticError("filter steps are too large")
    return length*a/(2*(1-a/12))


def visibility(temperature,field,columns):
    """Uniform Gibbs state on the ideal ladder, with equal site magnetizations.

    Exponents give bounds without rounding an exponentially small positive
    quantity to zero. A sample is one independent copy of the entire window.
    """
    _guard()
    if (type(temperature) is not Q or temperature<=0 or type(field) is not Q or field<0
        or type(columns) is not int or columns<1):
        raise ValueError("need a positive temperature, nonnegative field and finite window")
    gap=G0*MU0*field-2*J1-R1
    out=dict(columns=columns,excess_Zeeman_lower_meV=g.down(gap,12),
             down_spin_upper_exponent=0,distance_upper_exponent=0,
             copies_lower_exponent_for_95_percent=0)
    if gap<=0:
        return out
    rate=gap/(KB_UP*temperature)-1
    k=max(0,floor(rate/LOG10_HI))
    n=2*columns
    count_digits=len(str(n-1))
    # Magnetization conservation makes the all-up vector an eigenstate.
    # D_N <= 1-(1-q)^N with q = n * 10^-k. If e>0 then q<=0.1,
    # hence N >= (1-q)*log(10)/q >= 10^e for 95% binary success.
    e=max(0,k-count_digits)
    out.update(down_spin_upper_exponent=k,distance_upper_exponent=e,
               copies_lower_exponent_for_95_percent=e)
    if e:
        # Bound normalized q conservatively without forming 10**k.
        q_hi=Q(n,10**(count_digits+min(e,12)))
        out.update(distance_coefficient_upper=g.up(Q(n,10**count_digits),12),
                   copies_coefficient_lower=g.down((1-q_hi)*LOG10_LO*10**count_digits/n,12))
    return out


def plan(temperature,field,rungs=1):
    """Construct a finite unwrapped certificate for every allowed exchange.

    Use a fixed positive spin temperature and field magnitude. The kB
    interval accounts for the energy to kelvin conversion.
    """
    _guard()
    if (type(temperature) is not Q or temperature<=0 or type(field) is not Q or field<0
        or type(rungs) is not int or rungs<1):
        raise ValueError("supply positive temperature, field magnitude and a positive target length")
    common=dict(temperature_K=str(temperature),field_T=str(field),target_rungs=rungs,
        transfer="Uniform field along the conserved axis. A finite window of a periodic bulk limit.",
        field_coupling_meV_T=[str(G0*MU0),str(G1*MU1)],
        model="Isotropic nearest-neighbor spin-half DIMPY ladder, no extra interactions")
    delta,choices=_cold(temperature)
    gamma=_gamma(rungs)
    margin=1-gamma*delta
    if margin<=0:
        return dict(**common,status="open",bulk_zero_field_margin=g.down(margin,12))
    theta=KB_UP*temperature/J0
    d=min(1-Q(row["beta"])*theta for row in choices)
    if d<=0:
        raise ArithmeticError("nonpositive pressure denominator")
    # Pick a ramp near the minimum of the leading-order support length.
    # Verify the actual budget, which also includes the nonlinear remainder.
    v=field*G1*MU1/(KB_LO*temperature)
    sensitivity=gamma/(d*margin)
    length=max(1,ceil(v/2),ceil(v*sqrt_ceiling(sensitivity/8,12)))
    ramp=_cost(v,length)
    required=sensitivity*(4+ramp)+(rungs-1)/margin
    m=max(16,2*rungs,2*(floor(required)+1))
    # m is even and larger than twice the minimum sufficient radius.
    # 1/m pays for closing the trial. The six seam widths and the
    # smooth-filter cost are a second, dimensionless variational debit.
    window=m+2*(length-1)
    actual,proof=g.energy_excess(temperature,other=J0*(3+ramp)/m,n=m)
    score=1-gamma*actual-Q(rungs-1,m)
    if score<margin/2 or score<=0:
        raise ArithmeticError("finite energy or seam correction failed")
    power=ceil(2*v*(m+length-1)/LOG10_LO)
    return dict(**common,status="joined factor required",
        bulk_zero_field_margin=g.down(margin,12),
        core_columns=m,ramp_steps=length,filtered_columns=window,
        field_ratio_upper=g.up(v,12),smooth_cost_upper=g.up(2*ramp,12),
        filtered_energy_excess_upper=g.up(actual,12),pressure_checks=proof,
        filtered_unwrapped_fraction_lower=g.down(score,12),
        exact_filtered_lower=str(score) if score<Q(1,10**12) else None,
        success_lower_exponent=power,visibility=visibility(temperature,field,window),
        conclusion="Every pure ensemble of this window needs positive weight on a single factor containing a whole physical rectangle in the core. The position may vary.")


def filter_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","normalization","temperature_K","field_T","target_rungs"))
    if (data["schema"]!="qr-field-filter/1" or data["kind"] not in ("model","design")
        or data["normalization"]!="DIMPY-isotropic-a-axis-ESR-bulk"
        or not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("declare the uniform field model and its transfer assumptions")
    out=plan(number(data["temperature_K"]),number(data["field_T"]),data["target_rungs"])
    out.update(source=data["source"],kind=data["kind"],assumptions=data["assumptions"],
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("field filter report mismatch")
    return out


def study():
    cases=[]
    for temp,targets in ((".07",(1,24,167)),("1.5",(1,12)),("2.6",(1,))):
        for length in targets:
            rows=[plan(Q(temp),Q(f),length) for f in (0,3,7,15,25,30,31,32,35,40,45,50,52)]
            cases.append(dict(temperature_K=str(Q(temp)),rungs=length,rows=rows))
    return dict(kind="model sensitivity over fields, no state measurement",
                sources=SOURCE["sources"],cases=cases)
