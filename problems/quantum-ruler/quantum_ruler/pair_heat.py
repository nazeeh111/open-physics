"""A two-spin thermal certificate with an arbitrary exterior.

Only the terms that touch the selected spins enter the bounds. In the
width model the bath and even the spin-contact operators may be many-body.
See docs/pair-heat.md for the operator and temperature assumptions.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json

from . import bridges as br
from .geometry import down,up
from .spectra import KB_UP, _MISSING, _keys, bounds, number, require_report, same_json

ZERO=Q(0)
ONE=Q(1)


@lru_cache(maxsize=512)
def exp_hi(v):
    if type(v) is not Q or not 0<=v<=160:
        raise ValueError("exponent must be between 0 and 160")
    parts=max(1,(v/4).__ceil__())
    return Q(up(br.exp_ceiling(v/parts)**parts,16))


def exp_lo(v):
    if type(v) is not Q or not 0<=v<=160:
        raise ValueError("exponent must be between 0 and 160")
    parts=max(1,(v/4).__ceil__())
    term=total=Q(1)
    for j in range(1,32):
        term*=v/(parts*j)
        total+=term
    return Q(down(Q(down(total,17))**parts,16))


def _contact(x,f):
    """Non-overlapping exterior spin contacts at the two ends."""
    e=exp_hi(3*x/4)
    a=(e+3/exp_lo(x/4))/4
    b=e-1/exp_hi(x/4)
    return Q(up(a*a+b*b*(f-Q(1,4))/4,16))


def _dyson(low,high,load):
    """An upper bound on the singlet deviation from the isolated dimer.
    Uses exact second order and a variance-controlled analytic tail.
    """
    z0,z1=3+exp_lo(low),3+exp_hi(high)
    f0=1-3/z0
    f1=1-3/z1
    # Each coefficient of the integrated kernel is nonnegative. The
    # upper argument high and the smaller subtracted fraction are safe.
    term=ONE
    kernel=ZERO
    for n in range(30):
        kernel+=term*(Q(1,n+2)-f0/(n+1))
        term*=high/(n+1)
    if high>=31:
        raise ValueError("Dyson kernel outside convergence screen")
    # term is high^30/30!. Enclose even the sum without the two denominators.
    kernel=2*(kernel+term/(1-high/31))/z0
    two=Q(3,8)*load**2*kernel
    neg=Q(3,4)*load**2*f1/z0
    power=Q(3,2)*load
    var=Q(3,8)+(f1-Q(1,4))/2
    rest=(1-f0)*var*Q(4,9)*(exp_hi(power)-1-power-power**2/2)
    if min(two,neg,rest)<0:
        raise ArithmeticError("sign failure in the response budget")
    return f0-neg-rest, f1+two+rest,dict(positive_second=up(two,12),
              negative_second_cost=up(neg,12),higher_orders=up(rest,12),
              integrated_kernel=up(kernel,12))


def evaluate(temperature,exchange,budget,extra=ZERO,*,mode="width"):
    """Return exact fractions enclosing the thermal pair, plus diagnostics.

    The budget is the full spectral width of the one-spin contacts in
    'width', the budget at EACH endpoint in 'distinct' or 'exchange'.
    """
    t0,t1=temperature
    j0,j1=exchange
    if (not all(type(x) is Q for x in (t0,t1,j0,j1,budget,extra))
        or not 0<t0<=t1 or not 0<=j0<=j1 or min(budget,extra)<0
        or mode not in ("width","exchange","distinct")):
        raise ValueError("supply exact positive temperatures, antiferromagnetic exchange and local budgets")
    low,high=j0/(KB_UP*t1),j1/(br.KB_LO*t0)
    load=budget/(br.KB_LO*t0)
    defect=extra/(br.KB_LO*t0)
    detail=dict(method=mode,ratio_ceiling=None,dyson=None)
    if max(high,load,defect)>30:
        return ZERO,ONE,ONE,dict(**detail,limit="outside high temperature comparisons")
    f0=1-3/(3+exp_lo(low))
    f1=1-3/(3+exp_hi(high))
    w=load if mode=="width" else 2*load
    options=[]
    if w*w<=1280:
        options.append((exp_hi(w*w/8),"width"))
    if mode=="distinct":
        options.append((_contact(load,f1),"distinct contacts"))
    if not options:
        return ZERO,ONE,ONE,dict(**detail,limit="too large for this bound")
    penalty,why=min(options)
    ratio=penalty*exp_hi(defect)
    singlet_min=f0/ratio
    singlet_max=1-(1-f1)/ratio
    concurrence_max=max(ZERO,2*singlet_max-1)
    detail.update(ratio_ceiling=up(ratio,12),partition_method=why,
                  isolated_singlet=[down(f0,12),up(f1,12)],
                  direct_singlet_upper=up(singlet_max,12))
    if mode!="width" and high<=1 and load<=1 and not extra:
        lower,upper,terms=_dyson(low,high,load)
        detail["dyson"]=dict(**terms,singlet_interval=[down(lower,12),up(upper,12)])
        singlet_min=max(singlet_min,lower)
        singlet_max=min(singlet_max,upper)
    if not ZERO<=singlet_min<=f0<=f1<=singlet_max<=ONE or not max(ZERO,2*singlet_min-1)<=concurrence_max<=1:
        raise ArithmeticError("thermal comparison misses the uncoupled limit")
    return singlet_min,singlet_max,concurrence_max,detail


def assumptions(mode):
    if mode=="width":
        return ("Global Gibbs equilibrium. Selected spin-half pair. Budget covers the spectral diameter "
                "of all one-endpoint contacts together. Additional terms need a separate defect width.")
    return ("Global Gibbs equilibrium. Selected spin-half pair with contacts to exterior spin-half sites. "
            "The budget caps the sum of largest singular values of real 3 by 3 exchange matrices at EACH endpoint. "
            +("No exterior site shared. " if mode=="distinct" else "Shared exterior sites allowed. ")
            +"Additional terms need a separate defect width.")


def summarize(temperature,exchange,budget,extra=ZERO,*,mode="width"):
    l,h,u,proof=evaluate(temperature,exchange,budget,extra,mode=mode)
    return dict(temperature_K=list(map(str,temperature)),exchange_meV=list(map(str,exchange)),
                required_model=assumptions(mode),
                budget_meV=str(budget),extra_width_meV=str(extra),mode=mode,
                singlet=[down(l,12),up(h,12)],concurrence=[down(max(ZERO,2*l-1),12),up(u,12)],
                status="separable" if not u else "entangled" if 2*l>1 else "open",proof=proof)


def pair_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","normalization","source","assumptions","temperature_K",
          "exchange_meV","budget_meV","extra_width_meV","mode"))
    if (data["schema"]!="qr-pair-heat/1" or data["kind"] not in ("model","design","simulation")
        or data["normalization"]!="thermal-singlet-contact-envelope"
        or not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("declare a Gibbs model and the meaning of the contact budget")
    out=summarize(bounds(data["temperature_K"]),bounds(data["exchange_meV"]),number(data["budget_meV"]),
                  number(data["extra_width_meV"]),mode=data["mode"])
    out.update(source=data["source"],kind=data["kind"],assumptions=data["assumptions"],
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
        scope="Original selected pair. Concurrence ceiling comes from all filtered witnesses, not its singlet overlap alone.")
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("thermal pair report mismatch")
    return out


def model_inputs(name):
    j0,j1,k0,k1,r,_=br._weights(br.TABLE['scenarios'][name])
    return (j0,j1),k1+r


def copper(temp,profile="dispersion",mode="distinct",extra=ZERO):
    j,l=model_inputs(profile)
    return summarize(temp,j,l*(2 if mode=="width" else 1),extra,mode=mode)


def dimer_grid():
    cases={}
    for name in br.TABLE["scenarios"]:
        points=tuple(map(Q,("2.99","3.99","4","4.19","4.2","4.42","4.52","4.9","5.04","5.05","5.1","7")))
        cases[name]={mode:[copper((t,t),name,mode) for t in points] for mode in ("width","distinct")}
    return dict(kind="model predictions with an unrestricted exterior",profiles=cases)
