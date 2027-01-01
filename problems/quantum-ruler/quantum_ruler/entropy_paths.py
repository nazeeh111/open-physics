"""Magnetic entropy and the graph of entangled pair marginals.

Nats per spin half throughout the proof. An edge refers to the reduced
state on its endpoints. Entanglement in larger groups is unrestricted.
See docs/entropy.md for the hypotheses and the conditional entropy lemma.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json

from .geometry import down,up
from .extent import sqrt_lower
from .matching import _ln_interval
from .spectra import _MISSING,_keys,bounds,number,require_report,same_json

Z=Q(0)
ONE=Q(1)
HALF=Q(1,2)
QUARTER=Q(1,4)
R=Q("8.31446261815324")  # J per mole per kelvin, exact SI constants
TWO=_ln_interval(Q(2))
ROOT3=tuple((a+b)/2 for a,b in zip(TWO,_ln_interval(Q(3,2))))
COST=(TWO[0]-ROOT3[1],TWO[1]-ROOT3[0])
LABELS=("no-symmetry","bravais","ladder","symmetric-ladder")


@lru_cache(maxsize=2048)
def _log(x):
    if type(x) is not Q or x<=0:
        raise ValueError("logarithm needs a positive rational")
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<Q(2)**e:
        e-=1
    t=x/(Q(2)**e)
    if not 1<=t<=2:
        raise ArithmeticError("logarithm reduction")
    # Round after range reduction to cap denominator growth.
    lo=_ln_interval(Q(down(t,17)))[0]
    hi=_ln_interval(Q(up(t,17)))[1]
    return Q(down(lo+min(e*v for v in TWO),15)),Q(up(hi+max(e*v for v in TWO),15))


# Sharp constants for the linear concurrence bounds. See docs/amount.md.
PATH_PRICE=_log(1+sqrt_lower(Q(2),18))[0]
MATCH_PRICE=_log((3+sqrt_lower(Q(5),18))/2)[0]
PRECISION_REASON="The physical entropy ceiling overlaps the input at the current numerical precision."


def deficit(y):
    """Enclose log(4) minus the entropy of the Werner state at -dot=y."""
    if type(y) is not Q or not Z<=y<=3*QUARTER:
        raise ValueError("require a nonnegative magnitude at most 3/4")
    p=QUARTER+y
    if p==1:
        return tuple(2*v for v in TWO)
    return tuple(p*a+(1-p)*b for a,b in zip(_log(4*p),_log(4*(1-p)/3)))


def required_deficit(x,y):
    """Infimum of entropy deficit per disjoint pair with at least x entangled.

    Here y is the required nonnegative lower bound on the mean magnitude.
    """
    if not (type(x) is Q and type(y) is Q and Z<=x<=1 and Z<=y<=3*QUARTER):
        raise ValueError("invalid fraction or warm magnitude")
    if y>=QUARTER:
        return deficit(y)
    if x>=4*y:
        return tuple(x*v for v in COST)
    residual=deficit((y-QUARTER*x)/(1-x))
    return tuple(x*a+(1-x)*b for a,b in zip(COST,residual))


def matching(s,cold,warm):
    """Equal-weight matching covering all spins. No assumption of homogeneity."""
    if (not all(type(t) is Q for t in (s,cold,warm)) or s<0
        or not 0<=cold<=3*QUARTER or not 0<=warm<=3*QUARTER):
        raise ValueError("invalid entropy or calibrated pair lower means")
    cap=2*(TWO[1]-s)
    gap,top=deficit(warm)
    if cap<gap:
        return dict(status="inconsistent",excess_nats_per_pair_lower=down(gap-cap,12))
    if s>0 and 2*(TWO[0]-s)<top:
        return dict(status="open",reason=PRECISION_REASON)
    # Every tested upper endpoint is proved by a lower bound on the
    # necessary deficit. A failed comparison alone never proves feasibility.
    low,high=0,10**10
    if warm<=QUARTER:
        while high-low>1:
            mid=(low+high)//2
            if required_deficit(Q(mid,10**10),warm)[0]>cap:
                high=mid
            else:
                low=mid
    upper=Q(high,10**10)
    base=max(Z,2*cold-HALF)
    loss=max(Z,base-upper)
    return dict(status="loss required" if loss else "open",
         cold_magnitude_lower=str(cold),warm_magnitude_lower=str(warm),
         cold_entangled_weight_lower=down(base,10),warm_entangled_weight_upper=up(upper,10),
         entangled_then_separable_lower=down(loss,10),deficit_ceiling_per_pair=up(cap,12),
         warm_mean_concurrence_upper=up(min(ONE,cap/MATCH_PRICE),12),
         mean_concurrence_decrease_lower=down(base-min(ONE,cap/MATCH_PRICE),12),
         scope="Uniformly sampled perfect matching of the same physical sites. Open does not prove feasibility.")


def limits(s,symmetry):
    if type(s) is not Q or s<0 or symmetry not in LABELS:
        raise ValueError("use a nonnegative entropy and a supported symmetry")
    out=dict(entropy_lower_nats_per_spin=down(s,14),
             entropy_lower_J_per_mol_spin_K=down(s*R,12),symmetry=symmetry)
    if s>TWO[1]:
        return dict(out,status="inconsistent")
    if s>TWO[0]:
        return dict(out,status="open",reason=PRECISION_REASON)
    count=(TWO[1]-s)/COST[0]
    verdict="open"
    if symmetry=="bravais" and count<=1:
        verdict="all pairs separable"
    if symmetry in ("ladder","symmetric-ladder") and count<=HALF:
        verdict="all pairs separable"
    elif symmetry=="symmetric-ladder" and count<=1:
        verdict="only rung pairs may be entangled"
    excluded=verdict=="all pairs separable"
    return dict(out,status=verdict,
        maximum_path_forest_edges_per_spin=up(Z if excluded else min(ONE,count),12),
        maximum_path_forest_concurrence_per_spin=up(Z if excluded else min(ONE,(TWO[1]-s)/PATH_PRICE),12),
        maximum_disjoint_entangled_pair_fraction=up(Z if excluded else min(ONE,2*count),12),
        scope="Bounds reduced two-spin states. Symmetry conclusions require infinite translation orbits. No separability claim for larger factors.")


def targets():
    def row(v):
        return dict(nats_per_spin_upper=up(v,14),
            fraction_of_log_two_upper=up(v/TWO[0],12),J_per_mol_spin_K_upper=up(v*R,12))
    return dict(entangled_path=row(TWO[1]-COST[0]),
        entangled_perfect_matching=row(TWO[1]-COST[0]/2),
        entangled_half_matching=row(TWO[1]-COST[0]/4),
        cost_per_edge_nats=[down(COST[0],14),up(COST[1],14)],
        path_concurrence_price_lower=down(PATH_PRICE,14),matching_concurrence_price_lower=down(MATCH_PRICE,14))


def _heat(data,endpoint):
    _keys(data,("baseline_through_K","baseline_lower_J_per_mol_spin_K","bins",
           "total_debit_J_per_mol_spin_K"))
    last=number(data["baseline_through_K"])
    base=number(data["baseline_lower_J_per_mol_spin_K"])
    debit=number(data["total_debit_J_per_mol_spin_K"])
    if not (0<=last<=endpoint and min(base,debit)>=0 and type(data["bins"]) is list):
        raise ValueError("check the baseline, debit and heat bins")
    gross=base
    for b in data["bins"]:
        _keys(b,("temperature_K","heat_lower_J_per_mol_spin"))
        a,z=bounds(b["temperature_K"])
        q=number(b["heat_lower_J_per_mol_spin"])
        if not (last<=a<z<=endpoint and q>=0):
            raise ValueError("ordered disjoint heat bins above baseline and below endpoint required")
        gross+=q/z
        last=z
    return max(Z,(gross-debit)/R),dict(
        method="magnetic calorimetry",gross_lower_J_per_mol_spin_K=down(gross,12),
        debit_J_per_mol_spin_K=str(debit),
        required="Stable spin entropy with nonnegative heat. Subtract all lattice, field-path, impurity and spin-transfer errors or give a direct baseline.")


def _work(data,endpoint):
    _keys(data,("lower_isotherm_K","reference_field_T","segments","total_debit_J_per_mol_spin"))
    cold=number(data["lower_isotherm_K"])
    field=number(data["reference_field_T"])
    rows=data["segments"]
    debit=number(data["total_debit_J_per_mol_spin"])
    if not (0<=cold<endpoint and field>0 and type(rows) is list and rows and debit>=0):
        raise ValueError("require two isotherms and a common positive reference field")
    total=Z
    last=Z
    for r in rows:
        _keys(r,("field_T","paired_area_lower_J_per_mol_spin"))
        l,h=bounds(r["field_T"])
        if not last==l<h:
            raise ValueError("the difference of the two isotherms must cover the entire field path")
        total+=number(r["paired_area_lower_J_per_mol_spin"])
        last=h
    if last!=field:
        raise ValueError("the path must end at the reference field")
    s=max(Z,(total-debit)/(R*(endpoint-cold)))
    return s,dict(method="two equilibrium magnetic work integrals at fixed temperatures",
        lower_isotherm_K=str(cold),reference_field_T=str(field),
        cold_minus_warm_area_lower_J_per_mol_spin=down(total,12),
        area_debit_J_per_mol_spin=str(debit),
        required="Same spin system, fixed Hamiltonian at each field. Zero-field entropy at the higher temperature. Input areas integrate cold minus warm conjugate magnetization including negative segments.")


def entropy_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","normalization","symmetry",
                "temperature_K","field_T"),("heat","work","matching"))
    if (data["schema"]!="qr-entropy/1" or data["kind"] not in ("measurement","fit","design","simulation")
        or data["normalization"]!="spin-half-magnetic-entropy-per-mole-of-spins"
        or not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))
        or ("heat" in data)==("work" in data)):
        raise ValueError("provide exactly one spin entropy route")
    t=number(data["temperature_K"])
    f=number(data["field_T"])
    if t<=0 or f<0 or "work" in data and f:
        raise ValueError("require positive endpoint temperature and valid field, zero for work mode")
    s,details=(_heat(data["heat"],t) if "heat" in data else _work(data["work"],t))
    out=limits(s,data["symmetry"])
    if "matching" in data:
        m=data["matching"]
        _keys(m,("cold_magnitude_lower","warm_magnitude_lower"))
        cold=number(m["cold_magnitude_lower"])
        warm=number(m["warm_magnitude_lower"])
        ans=matching(s,cold,warm)
        if data["symmetry"]=="bravais":
            # In a translation-invariant Bravais state, a matching
            # mean needs some displacement reaching at least that mean.
            lo,hi=deficit(warm)
            if s>TWO[1]-lo:
                ans=dict(status="inconsistent",reason="The warm magnitude conflicts with the translation entropy bound.")
            elif s>TWO[0]-hi:
                ans=dict(status="open",reason=PRECISION_REASON)
        if out["status"]=="all pairs separable" and warm>QUARTER:
            ans=dict(status="inconsistent",reason="The warm floor requires an entangled pair despite the symmetry exclusion.")
        if ans["status"]=="inconsistent" or out["status"]=="inconsistent":
            out=dict(status="inconsistent",entropy_lower_nats_per_spin=down(s,14))
            if ans["status"]!="inconsistent":
                ans=dict(status="inconsistent",reason="The entropy floor exceeds the physical maximum.")
        elif "reason" in ans or "reason" in out:
            out=dict(status="open",reason=PRECISION_REASON,entropy_lower_nats_per_spin=down(s,14))
            ans=dict(status="open",reason=PRECISION_REASON)
        elif out["status"]=="all pairs separable":
            base=max(Z,2*cold-HALF)
            ans.update(status="loss required" if base else "open",warm_entangled_weight_upper=up(Z,10),
                entangled_then_separable_lower=down(base,10),warm_mean_concurrence_upper=up(Z,12),
                mean_concurrence_decrease_lower=down(base,12),uses_symmetry=True)
        out["matching"]=ans
    out.update(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
        temperature_K=str(t),field_T=str(f),reduction=details,
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("entropy report mismatch")
    return out


def study():
    return dict(kind="entropy conditions, no magnetic entropy measurements supplied",
        thresholds=targets(),ladder=[limits(Q(t),"symmetric-ladder")
        for t in (".45",".5",".5493",".54931",".55",".575",".60",".62122",".62123",".65",".69")],
        matching=[dict(entropy_nats=s,answers=[matching(Q(s),HALF,Q(y)) for y in ("0",".124",".153",".18")])
        for s in (".63",".65",".655",".657",".658",".66",".665",".67",".68")])
