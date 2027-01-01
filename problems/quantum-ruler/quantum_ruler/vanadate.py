"""Can an averaged three-spin state cease to be genuinely entangled?

An exchange and temperature test at the cold endpoint, an independent
entropy test at the warm endpoint, and a separate consistency check for
a published integration limit. See docs/vanadate.md.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json

from .entropy_paths import TWO,COST,PATH_PRICE,PRECISION_REASON,R,Z,ONE,HALF,_log
from .extent import sqrt_lower,sqrt_ceiling
from .geometry import DATA,down,up
from .spectra import _MISSING,_keys,number,require_report,same_json

LEDGER=json.loads((DATA/"chains.json").read_text())
CAP=LEDGER["proof"]
QUARTER=Q(1,4)
BIS_LIMIT=(1+sqrt_ceiling(Q(5),16))/4
SPREAD=Q(CAP["center_ceiling"])


@lru_cache(maxsize=16)
def _price(q):
    """Entropy deficit in nats at the boundary of a correlation ball.

    q denotes eight times the purity of a time-reversal invariant
    three-qubit state minus one. Its paired spectrum has four entries.
    """
    if type(q) is not Q or not 0<q<Q(1,3):
        raise ValueError("use a positive purity excess below 1/3")
    lower=[]
    for k in (1,2,3):
        a=Q(k,4)
        p=a+sqrt_lower(k*(4-k)*q,16)/4
        lower.append(p*_log(p/a)[0]+(1-p)*_log((1-p)/(1-a))[0])
    return min(lower)


def cold(t,j,b):
    """t is an upper temperature. j is a lower uniform exchange.
    b pays for all additional terms per chain spin. All are in kelvin.
    """
    if not all(type(x) is Q and x>=0 for x in (t,j,b)) or not j:
        raise ValueError("positive exchange and nonnegative temperature and debit needed")
    a=Q(CAP["trial_gain"])
    cases=[]
    for beta,press in CAP["ring_pressures"].items():
        k,p=Q(beta),Q(press)
        if p<k*a:
            raise ArithmeticError("invalid pressure comparison")
        if j>k*t:
            cases.append(((j*a-b-t*p)/(j-k*t),k))
    g,k=max(cases)
    g=max(-QUARTER,g)
    c=max(Z,2*g-HALF)
    f=max(Z,(g-QUARTER)/SPREAD)
    w=max(Z,(2*g-BIS_LIMIT)/(1-BIS_LIMIT))
    return dict(exchange_lower_K=str(j),temperature_upper_K=str(t),trial_debit_K=str(b),
         selected_inverse_temperature=str(k),mean_negative_dot_lower=down(g,12),
         mean_concurrence_lower=down(c,12),entangled_edge_fraction_lower=down(f,12),
         aligned_genuine_weight_lower=down(w,12),physical_genuine_triple_fraction_lower=down(w,12),
         three_spins="genuine" if w else "open"),c,f,w


def warm(entropy,share,reversal):
    """Return the cost allowance per chain spin and its consequences."""
    if (type(entropy) is not Q or entropy<0 or type(share) is not Q or not 0<share<=1
        or type(reversal) is not bool):
        raise ValueError("check magnetic entropy, fraction of chain spins and time reversal")
    s=entropy/R
    out=dict(entropy_lower_J_per_mol_K=down(entropy,12),chain_fraction_lower=str(share),
        time_reversal_of_triple_mean=reversal)
    if s>TWO[1]:
        return dict(out,status="inconsistent"),None
    if s>TWO[0]:
        return dict(out,status="open",reason=PRECISION_REASON),None
    budget=(TWO[1]-s)/share
    f=min(ONE,budget/COST[0])
    c=min(ONE,budget/PATH_PRICE)
    q=_price(Q(5,27))
    spin_claim="biseparable" if reversal and 3*budget<=q else "open"
    return dict(out,status="conditional entropy test",deficit_per_chain_spin_upper=up(budget,12),
          entangled_edge_fraction_upper=up(f,12),mean_concurrence_upper=up(c,12),
          edge_mean="separable" if budget<=COST[0] else "open",
          triple_deficit_upper=up(3*budget,12),
          genuine_triple_cost_lower=down(q,12) if reversal else None,
          three_spins=spin_claim),budget


def compare(t0,t1,j,b,reported,debit,share,reversal):
    if (not all(type(x) is Q and x>=0 for x in (reported,debit,t1,t0)) or not t0<t1):
        raise ValueError("require ordered endpoint temperatures and nonnegative entropy inputs")
    h=max(Z,reported-debit)
    upper,room=warm(h,share,reversal)
    out=dict(warm_temperature_K=str(t1),warm=upper,reported_J_per_mol_K=str(reported),
             downward_allowance_J_per_mol_K=str(debit))
    lo,c,f,w=cold(t0,j,b)
    if room is None:
        return dict(out,status=upper["status"])
    loss=max(Z,f-room/COST[0])
    fall=c-min(ONE,room/PATH_PRICE)
    # These ceilings can be negative, in which case the displayed
    # precision of the given entropy cannot suffice even at zero debit.
    pair_allow=reported-R*(TWO[1]-share*f*COST[0])
    triple_allow=reported-R*(TWO[1]-share*_price(Q(5,27))/3)
    crossed=bool(w and upper["three_spins"]=="biseparable")
    return dict(out,cold=lo,
        status=("aligned triple changes" if crossed else "pair loss required" if loss else
                "mean decreases" if fall>0 else "open"),
        pair_loss_fraction_lower=down(loss,12),mean_concurrence_decrease_lower=down(fall,12),
        aligned_triple_change=crossed,
        minimum_capacity_safe_debit=up(max(Z,reported-R*TWO[0]),12),
        pair_loss_debit_strictly_below=down(pair_allow,12) if f else None,
        triple_change_debit_at_most=down(triple_allow,12) if w and reversal else None,
        scope="Pair loss counts physical intrachain links with equal weights. The three-spin result is for an aligned mean of consecutive triples. A specific triple’s change requires extra information. The sensitivities require a capacity-compatible TOTAL warm entropy floor, independently of the printed integration limit.")


def audit(start,end,j,extra,peak,reported,debit):
    """Thermal feasibility of an entropy increment under a heat ceiling.

    All inputs are upper bounds except the lower endpoint of integration
    and the reported entropy minus the debit. Temperatures in K. The peak
    is a bound on heat capacity in units of R.
    """
    if (not all(type(x) is Q and x>=0 for x in (start,end,j,extra,peak,reported,debit))
        or not 0<start<end or not peak or not j):
        raise ValueError("positive integration endpoints, peak and exchange needed")
    energy=Q(CAP["bulk_gain_ceiling"])*j+extra
    edge=min(end,start+energy/peak)
    z=peak*R*_log(edge/start)[1]
    floor=max(Z,reported-debit)
    return dict(status="incompatible" if floor>z else "open",
        start_K=str(start),end_K=str(end),exchange_upper_K=str(j),
        extra_heat_budget_K=str(extra),heat_capacity_over_R_upper=str(peak),
        maximum_heat_over_R_K=up(energy,10),latest_filled_temperature_K=up(edge,10),
        entropy_increment_upper_J_per_mol_K=up(z,12),
        tested_lower_J_per_mol_K=down(floor,12),unaccounted_entropy_lower_J_per_mol_K=down(max(Z,floor-z),12),
        scope="Check the literal integral only. No entanglement claim. The discrepancy need not be an error in the underlying measurements.")


def _header(data,fields,schema,supplied):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("kind","schema","source","assumptions","normalization",*fields))
    if (data["schema"]!=schema or data["kind"] not in ("summary","model","fit","simulation","design")
        or not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("declare the nature and scope of the input")


def _finish(data,out,supplied):
    out.update(source=data["source"],assumptions=data["assumptions"],kind=data["kind"],
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("chain comparison report mismatch")
    return out


def chain_report(data,supplied=_MISSING):
    fields=("cold_temperature_upper_K","warm_temperature_K","exchange_lower_K",
            "cold_debit_K_per_chain_spin","reported_entropy_J_per_mol_K",
            "downward_allowance_J_per_mol_K","chain_fraction_lower","time_reversal_of_triple_mean")
    _header(data,fields,"qr-chain/1",supplied)
    if data["normalization"]!="spin-half-chains-and-total-entropy-per-mole-of-spins":
        raise ValueError("this test requires an absolute total spin entropy")
    out=compare(*(number(data[k]) for k in fields[:-1]),data[fields[-1]])
    return _finish(data,out,supplied)


def audit_report(data,supplied=_MISSING):
    fields=("integration_start_K","integration_end_K","exchange_upper_K",
            "extra_heat_budget_K_per_spin","heat_capacity_over_R_upper",
            "reported_entropy_increment_J_per_mol_K","downward_allowance_J_per_mol_K")
    _header(data,fields,"qr-heat-audit/1",supplied)
    if data["normalization"]!="temperature-integral-per-mole-of-spin-halves":
        raise ValueError("this test requires an entropy increment over a fixed window")
    return _finish(data,audit(*(number(data[k]) for k in fields)),supplied)


def study():
    a=LEDGER
    s,h,ent=map(Q,(a["printed_start_K"],a["printed_end_K"],a["reported_entropy_J_per_mol_K"]))
    audits=[audit(s,h,Q(j),Q(e),Q(c),ent,Q(".25")) for j,e,c in
          ((a["susceptibility_fit_K"],".10",a["peak_heat_over_R"]),
           (a["calculated_chain_K"],".35",".35"),("7",".60",".35"),("7",".60",".40"))]
    cases=[compare(Q(t),h,Q(a["magnetization_fit_K"]),Q(b),ent,Q(d),Q(".95"),True)
           for t in ("0.2","0.25","0.4","0.5","1.0") for b in ("0",".08",".10",".15",".20",".25",".30",".4")
           for d in (".15",".25",".30",".35",".45",".60")]
    return dict(kind="reported inputs with separate endpoint and integral hypotheses",
             inputs=a,audits=audits,cases=cases,
             sensitivity="The 0.20 and 0.25 K rows are hypothetical extrapolations to the magnetic ordering region. They are not heat measurements.")
