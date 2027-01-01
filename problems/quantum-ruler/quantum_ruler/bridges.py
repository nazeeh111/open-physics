"""Four-spin tests on an array of dimers. See docs/bridges.md.

The energy audit and the conditional thermal prediction are deliberately
separate. No value from the energy audit enters the thermal calculation.
"""
from fractions import Fraction as Q
from functools import lru_cache
import json

from .geometry import DATA, down, up
from .plaquettes import sqrt_upper
from .spectra import KB_UP, bounds

TABLE = json.loads((DATA/"bridges.json").read_text())
KB_LO = Q(".086173")
COEFF = Q(".615")
PAIR_ANGLE = Q("3.5")
RESERVE = (Q(0), Q(".110"), Q(".225"))
OTHER_RESERVE = (Q(".150"), Q(".190"))
NEIGHBOR = Q(".135")


def singlet_gain(t):
    """Upper bound on minus the smallest eigenvalue of the quartet witness."""
    if type(t) is not Q or t<COEFF:
        raise ValueError("use a certified quartet coefficient")
    a=2*t-Q(1,2)
    return (sqrt_upper(a*a+Q(3,4))-a)/2


def _weights(s):
    j0,j1=bounds(s["strong_meV"])
    k0,k1=bounds(s["along_meV"])
    r,l=map(Q,(s["other_per_spin_meV"],s["other_single_meV"]))
    if not (0<j0<=j1 and 0<k0<=k1 and 0<=l<=r<=2*l and r<=k1):
        raise ValueError("invalid network budgets")
    return j0,j1,k0,k1,r,l


def stars(s):
    """Each entry supplies a local operator bound in meV per dimer."""
    j,_,_,k,r,peak=_weights(s)
    for gamma,v in zip(RESERVE,s["star_debits_meV"],strict=True):
        yield dict(group="all",center=j-gamma,edges=(k,r) if r else (k,),
                   reserve=gamma,debit=Q(v))
    if r:
        for gamma,v in zip(OTHER_RESERVE,s["other_debits_meV"],strict=True):
            yield dict(group="other",center=j-2*k*COEFF-gamma,edges=(peak,r-peak),
                       reserve=gamma,debit=Q(v))
    elif any(map(Q,s["other_debits_meV"])):
        raise ValueError("no untested edges to charge")


def trial(s):
    """Uniform energy gain per spin for an eight-dimer singlet tile."""
    j0,j1,k0,k1,r,h=_weights(s)
    a=Q(s["trial"])
    g=Q(21,16)  # seven internal bridges, each with second moment 3/16
    if a<=0:
        raise ValueError("trial amplitude must be positive")
    value=g*((2*a+a*a/2)*k0-2*a*a*j1)/(16*(1+g*a*a))
    if value<=0:
        raise ValueError("need a strictly improving trial")
    return value


@lru_cache(maxsize=256)
def exp_ceiling(x):
    """Positive exponential, rounded up including the geometric tail."""
    if type(x) is not Q or not 0<=x<=4:
        raise ValueError("positive Taylor bound outside its range")
    term=total=Q(1)
    for i in range(1,43):
        term*=x/i
        total+=term
    return Q(up(total+term*x/(43-x),16))


@lru_cache(maxsize=256)
def _negative_exp(x):
    """Upper bound on exp(-x) by a positive polynomial denominator."""
    if x<0:
        raise ValueError("negative cost")
    term=total=Q(1)
    x=min(x,Q(40))
    for i in range(1,83):
        term*=x/i
        total+=term
    return Q(up(1/total,15))


def heat(gamma,theta):
    """Upper bound for theta log(1 + 3 exp(-gamma/theta)), per dimer."""
    if not theta:
        return Q(0)
    return 3*theta*_negative_exp(gamma/theta)


def _filtered(x):
    """Integral over the imaginary-time dressing of a single insertion."""
    return (exp_ceiling(x)-1)/x if x else Q(1)


def hot(temp,s):
    """Sufficient separability tests by local filtering and a Dyson expansion.

    Here the clustered test covers any two *complete* dimers. The single-pair
    test is on the two individual spins of one strong dimer.
    """
    if type(temp) is not Q or temp<0:
        raise ValueError("temperature in kelvin must be nonnegative")
    _,j,_,k,r,_=_weights(s)
    skip=dict(strong_pair="open",between_dimers="open",all_pairs="open",
              strong_cost_upper=None,two_dimer_cost_upper=None)
    if temp*KB_LO<j/2:
        return skip
    beta=1/(temp*KB_LO)
    pref=3*beta/4
    total=k+r
    # x counts links crossing between the two selected groups, y links
    # to their environment. An isolated external insertion has zero trace.
    def charge(x,y):
        if max(x,y)>4:
            return None
        return exp_ceiling(x)*(exp_ceiling(y)-y)-1
    a=pref*_filtered(beta*j)
    b=pref*_filtered(beta*j/2)
    strong=charge(pref*j,2*total*pref)
    # The convex upper envelope of the cost over w in [0,k].
    caps=[charge(a*w,b*(4*total-2*w)) for w in (Q(0),k)]
    across=max(caps) if None not in caps and a*4*total<=4 else None
    within=strong is not None and strong<=1
    between=across is not None and across<=1
    return dict(strong_pair="separable" if within else "open",
                between_dimers="separable" if between else "open",
                all_pairs="separable" if within and between else "open",
                strong_cost_upper=up(strong,9) if strong is not None else None,
                two_dimer_cost_upper=up(across,9) if across is not None else None)


def _cold(temp,s,width):
    """Free energy of the zero-field model and a separate pair control."""
    j0,j1,k0,k1,r,_=_weights(s)
    theta=temp*KB_UP
    gain=trial(s)-width
    debit=list(map(Q,s["star_debits_meV"]))
    candidates=[(Q(v)+heat(g,theta),g) for v,g in zip(s["other_debits_meV"],OTHER_RESERVE,strict=True)]
    if not r:
        gamma=j0-2*k1*COEFF
        candidates=[(heat(gamma,theta),gamma)]
    price,reserve=min(candidates)
    margin=2*gain-price
    weight=max(Q(0),margin/(k1*singlet_gain(COEFF)))
    if weight>1:
        raise ArithmeticError("incompatible energy comparisons")
    # H(q)+q log 3 <= a q + log(1+3 exp(-a)). Use log(1+x) <= x.
    q=Q(1)
    den=RESERVE[2]-PAIR_ANGLE*theta
    if den>0:
        q=min(q,(debit[2]-2*gain+3*theta*_negative_exp(PAIR_ANGLE))/den)
    if q<0:
        raise ArithmeticError("incompatible triplet bound")
    # The scalar upper bounds concern singlet probabilities, not coherences.
    opposite=min(Q(1),Q(1,2)-Q(3,2)*(Q(1,10)-q))
    same=min(Q(1),Q(1,2)-Q(9,8)*(Q(1,9)-q))
    return dict(trial_gain_meV_per_spin=down(trial(s),10),
        allowed_extra_width_strictly_below_meV_per_spin=down(max(Q(0),trial(s)-price/2),10),
        other_triplet_reserve_meV=str(reserve),debit_upper_meV_per_dimer=up(price,10),
        test_margin_lower_meV_per_dimer=down(margin,10),
        four_spin_weight_lower=down(weight,9),
        four_spin="genuine" if weight else "open",mean_triplet_upper=up(q,9),
        mean_strong_concurrence_lower=down(max(Q(0),1-2*q),9),
        opposite_role_singlet_upper=up(opposite,9),same_role_singlet_upper=up(same,9),
        cross_pairs_if_symmetric="separable" if max(opposite,same)<=Q(1,2) else "open")


def model(temp,profile="dispersion",width=Q(0)):
    """The thermal theorem. Energy units are meV and temperature is in K."""
    if profile not in TABLE['scenarios']:
        raise ValueError("unknown exchange hypothesis")
    if any(type(z) is not Q or z<0 for z in (temp,width)):
        raise ValueError("expected nonnegative rational temperature and perturbation width")
    s=TABLE["scenarios"][profile]
    cold=_cold(temp,s,width)
    warm=hot(temp,s) if not width else dict(strong_pair="open",between_dimers="open",
          all_pairs="open",strong_cost_upper=None,two_dimer_cost_upper=None)
    if cold["four_spin"]=="genuine" and warm["between_dimers"]=="separable":
        raise ArithmeticError("inconsistent four-spin limits")
    if Q(cold["mean_strong_concurrence_lower"]) and warm["strong_pair"]=="separable":
        raise ArithmeticError("inconsistent pair limits")
    status="open"
    if warm["between_dimers"]=="separable":
        status="separable between dimers"
    elif cold["four_spin"]=="genuine":
        status="genuine four-spin entanglement"
    return dict(kind="conditional thermal model",material=TABLE['material'],profile=profile,
        temperature_K=str(temp),additional_width_meV_per_spin=str(width),
        assumptions="Zero field. Strong dimers with signed weak links, budgets and geometry in docs/bridges.md.",
        scope="aligned along-chain quartets weighted by exchange, each quartet only with equivalence",
        pair_scope="cold cross pairs need spin rotation invariance and equivalent translated pairs",
        verdict=status,low_temperature=cold,high_temperature=warm)


def work_audit(profile="dispersion",extra=Q(0)):
    """Confront a reported integrated magnetization with two energy floors.

    extra is an upward correction to the reported upper endpoint. These are
    consistency screens. A non-contradiction does not establish agreement.
    """
    if profile not in TABLE['scenarios'] or type(extra) is not Q or extra<0:
        raise ValueError("unknown profile or negative allowance")
    s=TABLE["scenarios"][profile]
    j0,j,k0,k,r,_=_weights(s)
    obs=TABLE["energy"]
    theta=KB_UP*Q(obs["temperature_K"])
    U=Q(obs["reported_meV_per_spin"])+Q(obs["printed_error"])+extra
    e0,e1,_=map(Q,s["star_debits_meV"])
    lower=-3*j/8-e0/2
    free=-3*j/8-(e1+heat(RESERVE[1],theta))/2
    def comparison(bound,upper=U):
        return dict(floor_meV_per_spin=down(bound,10),
                    clearance_meV_per_spin=down(bound-upper,10),
                    status="incompatible" if upper<bound else "open")
    # Subtract the original authors' own reference before transferring any
    # quantity between samples. The bare Zeeman conversion is still needed.
    printed=Q(obs["reference_aligned_meV_per_spin"])
    radius=Q(obs["reference_printed_error"])
    reference=(printed-radius,printed+radius)
    aligned=((j0+k0-r)/8,(j+k+r)/8)
    difference=U-reference[0]
    apart=aligned[0]>reference[1] or aligned[1]<reference[0]
    return dict(kind="reported integral consistency test",profile=profile,
          upward_allowance_meV_per_spin=str(extra),upper_meV_per_spin=str(U),
          ground_interpretation=comparison(lower),
          isothermal_interpretation=comparison(free),
          condition="Ground and isothermal comparisons require a correct common polarized exchange reference.",
          aligned_exchange=dict(model_range=list(map(str,aligned)),reported_range=list(map(str,reference)),
                                status="incompatible" if apart else "open"),
          relative_work=dict(upper_meV_per_spin=str(difference),
               condition="Transfer only the integrated magnetic term and the Zeeman conversion.",
               **comparison(free-aligned[1],difference)),
          entanglement_inferred_from_integral=False)


def study():
    from .quartet import demonstration
    examples=demonstration()
    for row in examples:
        for key in ("strong_dot","weak_dot"):
            a,b=bounds(TABLE["two_bond_fit"][key])
            if not a<=Q(row[key])<=b:
                raise ArithmeticError("the example does not match the printed bond bands")
    return dict(inputs=TABLE,two_bond_fit=dict(status="unresolved",compatible=examples),
            audit={p:[work_audit(p,Q(x)) for x in ("0",".001",".004")]
              for p in TABLE["scenarios"]},
            models={p:[model(Q(t),p) for t in TABLE["temperatures_K"]] for p in TABLE["scenarios"]})
