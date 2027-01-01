"""Directional pair constraints with resolved or bounded local levels.

The target pair is conditioned on BOTH sites occupying their chosen
doublets. The rest of the crystal is traced out without selection.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json

from .entropy_paths import _log, TWO, COST, R, Z, ONE, HALF, PRECISION_REASON, PATH_PRICE
from .extent import sqrt_ceiling
from .geometry import down,up,DATA
from .spectra import KB_UP,_keys,_MISSING,number,require_report,same_json

LEDGER=json.loads((DATA/"calorimetry.json").read_text())


def overhead(p,levels):
    """Upper entropy of a classical label, in nats/site."""
    if type(p) is not Q or not 0<=p<HALF or type(levels) is not int or levels<2:
        raise ValueError("provide an integer number of doublets and a leakage bound below 1/2")
    if not p:
        return Z
    return (1-p)*_log(1/(1-p))[1]+p*_log((levels-1)/p)[1]


def mixing(temperature,p,levels,gap,width,norm):
    """Independent sufficient check of a proposed upper leakage probability."""
    overhead(p,levels)
    if (not all(type(x) is Q for x in (temperature,gap,width,norm))
        or temperature<=0 or not p or gap<=0 or min(width,norm)<0):
        raise ValueError("positive temperature, gap and target required, nonnegative penalties")
    mix=sqrt_ceiling((1-p)/p,15)
    thermal=KB_UP*temperature*_log((levels-1)/p)[1]
    margin=gap-width-norm*mix-thermal
    return dict(temperature_K=str(temperature),bare_gap_lower_meV=str(gap),
        diagonal_allowance_meV=str(width),off_diagonal_norm_upper_meV=str(norm),
        thermal_allowance_meV=up(thermal,12),mixing_multiplier_upper=up(mix,12),
        margin_lower_meV=down(margin,12),sufficient=margin>=0,
        allowed_mixing_norm_lower_meV=down(max(Z,(gap-width-thermal)/mix),12)
          if gap-width>=thermal else None,
        scope="Global Gibbs equilibrium and the two block inequalities in docs/levels.md. An excitation peak alone does not bound either interaction block.")


def analyze(reported,debit,p,levels,translation):
    """One magnetic site per primitive cell, or a path-covering displacement."""
    h=overhead(p,levels)
    if (not all(type(v) is Q and v>=0 for v in (reported,debit))
        or type(translation) is not bool):
        raise ValueError("use nonnegative entropy and debit and a Boolean symmetry hypothesis")
    s=max(Z,(reported-debit)/R)
    slack=TWO[1]+h-s
    cutoff=R*(TWO[1]+h-COST[0]*(1-2*p))
    out=dict(levels=levels,reported_J_per_mol_K=str(reported),
        debit_J_per_mol_K=str(debit),higher_level_probability_upper=str(p),
        translation_equivalent=translation,
        entropy_lower_J_per_mol_K=down(R*s,12),
        label_entropy_upper_J_per_mol_K=up(R*h,12),
        required_entropy_J_per_mol_K_upper=up(cutoff,12),
        debit_boundary_lower_J_per_mol_K=down(reported-cutoff,12))
    if slack<0:
        return dict(out,status="inconsistent",minimum_debit_J_per_mol_K=down(-R*slack,12))
    floor=((1-p)*_log(1/(1-p))[0]+p*_log((levels-1)/p)[0]) if p else Z
    if s>TWO[0]+floor:
        return dict(out,status="open",reason=PRECISION_REASON)
    decision=slack<=COST[0]*(1-2*p)
    # For a path family of n-o(n) edges at most 2pn of their total
    # probability can be outside the two target doublets.
    return dict(out,status=(("every projected pair separable" if translation else
          "displacement-averaged projected pair separable") if decision else "open"),
        mean_simultaneous_occupancy_lower=down(1-2*p,12),
        successful_weight_mean_concurrence_upper=up(Z if translation and decision else
            min(ONE,slack/((1-2*p)*PATH_PRICE)),12),
        entangled_edge_fraction_upper=up(Z if translation and decision else min(ONE,2*p+slack/COST[0]),12),
        successful_weight_entangled_fraction_upper=up(Z if translation and decision else
            min(ONE,slack/((1-2*p)*COST[0])),12),
        scope="One site per primitive cell. Each fixed nonzero displacement in the bulk. Select the two endpoint doublets only. Translation equivalence requires the state and the target projectors to translate together. No conclusion about entanglement outside these doublets or in larger groups.")


def levels_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","source","kind","normalization","assumptions","temperature_K","field_T",
         "levels","reported_J_per_mol_K","debit_J_per_mol_K","higher_level_probability_upper",
         "translation_equivalent"),("mixing",))
    if (data["schema"]!="qr-levels/1" or data["kind"] not in ("measurement","summary","fit","design","simulation")
        or data["normalization"]!="magnetic-entropy-per-mole-of-ions-with-doublets"
        or not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("declare the magnetic entropy and level assignment")
    p=number(data["higher_level_probability_upper"])
    t=number(data["temperature_K"])
    f=number(data["field_T"])
    n=data["levels"]
    if t<=0 or f<0:
        raise ValueError("require positive temperature and field magnitude at least zero")
    out=analyze(number(data["reported_J_per_mol_K"]),number(data["debit_J_per_mol_K"]),p,n,
                data["translation_equivalent"])
    if "mixing" in data:
        a=data["mixing"]
        _keys(a,("bare_gap_lower_meV","diagonal_allowance_meV","off_diagonal_norm_upper_meV"))
        b=mixing(t,p,n,number(a["bare_gap_lower_meV"]),number(a["diagonal_allowance_meV"]),
                 number(a["off_diagonal_norm_upper_meV"]))
        if not b["sufficient"]:
            out=dict(status="open",reason="The supplied mixing budgets do not establish the proposed leakage cap.")
        out["mixing"]=b
    out.update(temperature_K=str(t),field_T=str(f),kind=data["kind"],source=data["source"],
        assumptions=data["assumptions"],leakage_basis="thermal comparison" if "mixing" in data else "supplied cap",
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("excited-level report mismatch")
    return out


def study():
    spec=LEDGER["selenides"]
    d=spec["levels"]
    q=Q(spec["reported_J_per_mol_K"])
    rows=[]
    for p in map(Q,spec["probabilities"]):
        rows.append(dict(p=str(p),checks=[analyze(q,Q(c),p,d,False) for c in spec["debits_J_per_mol_K"]],
            kybse2_model=mixing(Q(spec["test_temperature_K"]),p,d,Q(spec["gap_floor_meV"]),
                                 Q(spec["diagonal_allowance_meV"]),Q(spec["off_diagonal_norm_meV"])) if p else None))
    return dict(kind="conditional analysis of reported plateaus, no raw calorimetry",
        inputs=spec,rows=rows,scope="K and Rb are separate cases. The crystal-field comparison is for K only.")
