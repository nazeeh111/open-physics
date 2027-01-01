"""Reconcile two measurement registers and bound entanglement after losing a helper."""
from fractions import Fraction as Q
from itertools import combinations
import json
import re

from .extent import distance_square, extent, sqrt_lower, sqrt_ceiling
from .geometry import DATA, down, up

OBS=json.loads((DATA/"diamond.json").read_text())


def value_error(token):
    """Read the uncertainty on the last printed digits, without implicit rounding."""
    m=re.fullmatch(r"(-?\d+(?:\.\d+)?)(?:\((\d+)\))?",token)
    if not m:
        raise ValueError("expected a printed value with optional uncertainty in parentheses")
    x,e=m.groups()
    return Q(x),Q(int(e or 0),10**len(x.partition('.')[2]))


def _interval(tokens,n,bias):
    estimates=[value_error(t) for t in tokens]
    return min(x-e*n-bias for x,e in estimates),max(x+e*n+bias for x,e in estimates)


def _fidelities(tokens,n,bias):
    l,h=_interval(tokens,n,bias)
    if l>1 or h<0:
        raise ValueError("inconsistent overlap interval")
    return max(Q(0),l),min(Q(1),h)


def match(table):
    """Join the two tables by precession frequency centers, without using names."""
    other=[[1000*value_error(t)[0] for t in row] for row in table["cluster_kHz"]]
    lookup={}
    for i,row in enumerate(table["register_Hz"],1):
        pair=[value_error(t)[0] for t in row]
        distances=sorted((max(abs(x-y) for x,y in zip(pair,c,strict=True)),j)
                         for j,c in enumerate(other,1))
        if distances[0][0] or not distances[1][0]:
            raise ValueError("frequency match absent or ambiguous")
        lookup[f"C{i}"]=dict(site=distances[0][1],second_gap_Hz=str(distances[1][0]))
    if len(set(x["site"] for x in lookup.values()))!=len(lookup):
        raise ValueError("register match not injective")
    return lookup


def positions(table,errors=Q(2),additional=Q(0)):
    """Coordinate hull of four reported reconstructions, returned in nanometers."""
    if any(type(z) is not Q or z<0 for z in (errors,additional)):
        raise ValueError("nonnegative coordinate allowances required")
    lookup=match(table)
    boxes={}
    for key,loc in lookup.items():
        fits=table["coordinates_angstrom"][str(loc["site"])]
        if set(fits)!={"diamond","fit_diamond","cubic","fit_cubic"}:
            raise ValueError("missing reconstruction")
        box=[]
        for values in zip(*fits.values(),strict=True):
            ends=[]
            for t in values:
                val,err=value_error(t)
                last=Q(1,10**len(t.split("(")[0].partition('.')[2]))
                # Allow rounding of the center and either of the fitted errors.
                delta=last/2+additional
                if "(" in t:
                    delta+=errors*(err+last/2)
                ends.append((val-delta,val+delta))
            box.append((min(x for x,_ in ends)/10,max(y for _,y in ends)/10))
        boxes[key]=box
    return boxes


def assistance(g,loss=Q(0)):
    """All proper subsets of size >= 2, deterministic phase correction, no selection."""
    if (type(g) is not Q or type(loss) is not Q or not 0<=g<=1 or not 0<=loss<=1):
        raise ValueError("fidelity floor and possible protocol loss must lie in [0,1]")
    observed=max(Q(0),g-loss)
    root=sqrt_ceiling(g*(1-g),14)
    missing=Q(1) if g<=Q(1,2) else Q(1,2)+root
    bare_c=min(Q(1),2*missing-1)
    corrected_c=max(Q(0),2*observed-1)
    aligned=(4*g/3-1 if g<=Q(9,10) else Q(1,2)-root)-loss
    return dict(ghz_floor=str(g),protocol_loss=str(loss),
                loss_reference='ideal parity correction on the same input',
                output_overlap_lower=down(observed,9),
                erasure_overlap_upper=up(missing,9),
                advantage_over_erasure_lower=down(observed-missing,9),
                pair_concurrence_after_lower=down(corrected_c,9),
                pair_concurrence_missing_upper=up(bare_c,9),
                pair_concurrence_gain_lower=down(corrected_c-bare_c,9),
                fixed_target_gain_lower=down(max(-1,aligned),9),
                beats_erasure=observed>missing,
                beats_fixed_target=aligned>0)


def _matching_vertices(names):
    """One round per vertex other than the fixed vertex, for even order."""
    if len(names)<2 or len(names)%2 or len(set(names))!=len(names):
        raise ValueError("need an even number of distinct sites")
    a=names[1:]
    m=len(a)
    out=[]
    for t in range(m):
        r=[[names[0],a[t]]]+[[a[(t+k)%m],a[(t-k)%m]] for k in range(1,(m+1)//2)]
        if sorted(x for edge in r for x in edge)!=sorted(names):
            raise ArithmeticError("two edges overlap")
        out.append(r)
    edges={frozenset(p) for row in out for p in row}
    if edges!={frozenset(p) for p in combinations(names,2)}:
        raise ArithmeticError("incomplete matching construction")
    return out


def _star_inequality(p,q):
    """Trace distance lower bound for two states targeting different neighbors."""
    simple=p+q-Q(3,2)
    if min(p,q)<Q(1,2):
        return max(Q(0),simple)
    z=sqrt_lower(Q(3,4),14)
    def gap(t):
        return z*(2*t-1)-sqrt_ceiling(t*(1-t),14)
    return max(Q(0),simple,(gap(p)+gap(q))/2)


def _pairs(obs,n,bias,boxes):
    rows={}
    for edge,tokens in obs["bell_overlap"].items():
        left,right=edge.split("-")
        lo,hi=_fidelities(tokens,n,bias)
        row=dict(lower=str(lo),upper=str(hi),entanglement_certified=lo>Q(1,2),
                 concurrence_lower=down(max(Q(0),2*lo-1),6))
        if left in boxes and right in boxes:
            a,b=distance_square(boxes[left],boxes[right])
            row.update(distance_lower_nm=down(sqrt_lower(a),6),distance_upper_nm=up(sqrt_ceiling(b),6))
        rows[edge]=row
    names=obs["register"]
    if set(rows)!={a+"-"+b for a,b in combinations(names,2)}:
        raise ValueError("expected the complete pair experiment")
    star=[(Q(rows[names[0]+"-"+name]["lower"]),name) for name in names[1:]]
    star.sort(reverse=True)
    size=1
    gap=Q(0)
    for length in range(2,len(star)+1):
        t=_star_inequality(star[length-1][0],star[length-2][0])
        if t<=0:
            break
        gap=t
        size=length
    return dict(pairs=rows,pair_exclusions=sum(p["entanglement_certified"] for p in rows.values()),
                distinct_output_templates_lower=size,templates_sufficient=len(star),
                star_members=[n for _,n in star[:size]],
                trace_distance_lower=down(gap,9),
                far_minus_near_overlap_lower=str(Q(rows["C2-C5"]["lower"])-Q(rows["C1-C6"]["upper"])))


def analyze_register(n,bias,coordinate_errors=Q(2),extra_angstrom=Q(0),protocol_loss=Q(0)):
    """Sensitivity only, no confidence level is attached to n."""
    if any(type(t) is not Q or t<0 for t in (n,bias,coordinate_errors,extra_angstrom,protocol_loss)):
        raise ValueError("use nonnegative exact budgets")
    d=OBS["imaging"]
    boxes=positions(d,coordinate_errors,extra_angstrom)
    groups=[]
    for obs in OBS["ghz_overlap"]:
        sites=obs["sites"]
        if len(sites)<3:
            continue
        lo,hi=_fidelities([v for k,v in obs.items() if k!="sites"],n,bias)
        carbons={s:boxes[s] for s in sites if s in boxes}
        shape=extent(carbons)
        groups.append(dict(sites=sites,ghz_upper=str(hi),
                           genuine_weight_lower=down(max(Q(0),2*lo-1),8),
                           common_carbon_factor_certified=lo>Q(1,2),carbon_geometry_nm=shape,
                           **assistance(lo,protocol_loss)))
    return dict(kind="prepared-register sensitivity",temperature_K=OBS["temperature_K"],
                error_multiple=str(n),additional_fidelity_error=str(bias),
                coordinate_error_multiple=str(coordinate_errors),coordinate_extra_A=str(extra_angstrom),
                protocol_loss=str(protocol_loss),groups=groups,
                **_pairs(OBS,n,bias,boxes))


def study():
    d=OBS["imaging"]
    return dict(join=match(d),
                nominal_angstrom={k:d["coordinates_angstrom"][str(v["site"])]["diamond"]
                                  for k,v in match(d).items()},
                templates=_matching_vertices(OBS["register"]),
                scenarios=[analyze_register(Q(m),Q(e),Q(c)) for m,e,c in
                           [(0,0,0),(1,0,1),(2,"0.01",2),(3,"0.03",3),(4,"0.05",4)]])
