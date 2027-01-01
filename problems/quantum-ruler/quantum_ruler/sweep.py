"""An absolute-gain independent ladder test from binned magnetometry.

See docs/sweep.md for the three distinct thermodynamic hypotheses.
All operators are normalized per spin. B is in tesla, J and losses in meV.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json

from . import geometry as geo
from .bridges import _negative_exp
from .spectra import KB_UP, _keys, _MISSING, bounds, number, require_report, same_json

J_MIN=Q("1.36")
TARGETS=(1,2,10,16,32,64,128)
MODES=("equilibrium","bath-down","bounded-heat-down","bounded-heat-up")


def _minimum(terms):
    """Minimize sum c_i x_i / sum x_i on signed independent mass intervals.

    The denominator is strictly positive. The residual against a candidate
    z is piecewise linear, changing slope only at the sorted c_i.
    """
    x=sum(c*l for c,l,h in terms)
    y=sum(l for c,l,h in terms)
    if y<=0:
        raise ValueError("net pickup mass needs a strictly positive lower bound")
    for c,l,h in sorted(terms):
        if x<=c*y:
            break
        x+=c*(h-l)
        y+=h-l
    z=x/y
    if sum(min((c-z)*l,(c-z)*h) for c,l,h in terms)!=0:
        raise ArithmeticError("failed centroid contact inequality")
    return z


def _terms(row,key,equilibrium,reverse=False):
    left,right=bounds(row["field_T"])
    for sign in ("positive","negative"):
        lo,hi=bounds(row[sign])
        a,b=bounds(row.get(sign+"_mean_T",row["field_T"]))
        if lo<0 or not left<=a<=b<=right:
            raise ValueError("variation masses must be nonnegative and means inside the bin")
        if equilibrium and sign=="negative" and hi>0:
            raise ValueError("isothermal equilibrium requires a monotone conjugate magnetization")
        if hi>0:
            positive=(sign=="positive")!=reverse
            yield (key,a,b,lo,hi) if positive else (key,b,a,-hi,-lo)


def read_bins(rows,equilibrium):
    if not isinstance(rows,list) or not rows:
        raise ValueError("need the complete sweep in ascending field order")
    edge=Q(0)
    parsed=[]
    for row in rows:
        _keys(row,("field_T","positive","negative"),("positive_mean_T","negative_mean_T"))
        left,right=bounds(row["field_T"])
        if not left==edge<right:
            raise ValueError("bins must tile the field range starting at zero")
        edge=right
        parsed.extend(_terms(row,left,equilibrium))
    if sum(row[3] for row in parsed)<=0:
        raise ValueError("net pickup mass may vanish or reverse")
    return parsed,edge


def read_path(rows,path,targets,down,change):
    """For pulses the numerator uses a chronological segment, even on field recrossings."""
    if (not isinstance(rows,list) or not rows or not isinstance(path,list)
        or len(path)!=len(rows)+1 or not isinstance(targets,list) or not targets
        or any(type(i) is not int or not 0<=i<=len(rows) for i in targets)
        or targets!=sorted(set(targets))):
        raise ValueError("give all chronological field endpoints and increasing target step indices")
    path=list(map(number,path))
    H=max(path)
    if H<=0 or (path[0],path[-1])!=((H,0) if down else (0,H)):
        raise ValueError("field endpoints must match the specified time direction")
    terms=[]
    envelope=[Q(0)]
    inner=[]
    for i in range(len(rows)):
        j=len(rows)-1-i if down else i
        row=rows[j]
        _keys(row,("field_T","positive","negative"),("positive_mean_T","negative_mean_T"))
        left,right=bounds(row["field_T"])
        start,stop=path[j:j+2]
        if not 0<=left<=right<=H or (left,right)!=tuple(sorted((start,stop))):
            raise ValueError("list every field reversal as a new step with matching segment bounds")
        if down:
            start,stop=stop,start
        segment=list(_terms(row,i,False,down))
        terms.extend(segment)
        if start!=stop:
            # Mean cumulative signal across this monotone field segment.
            low=high=envelope[-1]
            for _,a,b,_,h in segment:
                ends=(h*(stop-a)/(stop-start),h*(stop-b)/(stop-start))
                low+=min(ends)
                high+=max(ends)
            inner.append((low,high))
        envelope.append(envelope[-1]+sum(t[4] for t in segment))
    if sum(row[3] for row in terms)<=0:
        raise ValueError("net pickup mass may vanish or reverse")
    # For any signed segment sum S and total D, both +/- S - 2D/change
    # are nonincreasing in every net increment. The vector of upper
    # increments therefore minimizes every violation at the same time.
    least_high=max(envelope+[lo for lo,hi in inner])
    greatest_low=min(envelope+[hi for lo,hi in inner])
    if (least_high-greatest_low)*change>2*envelope[-1]:
        raise ValueError("declared change requires a polarization span above two")
    return terms,H,[(path[i],len(rows)-i if down else i,i) for i in targets]


def centroid(rows,target):
    """First moment from the target to the high endpoint, divided by full pickup."""
    lo=_minimum([(a if left>=target else Q(0),x,y) for left,a,b,x,y in rows])
    hi=-_minimum([(-b if left>=target else Q(0),x,y) for left,a,b,x,y in rows])
    if hi<lo:
        raise ArithmeticError("inverted moment range")
    return lo,hi


@lru_cache(maxsize=128)
def _comparisons(temp,loss,dm,dynamic):
    """At fixed pressure slope, the two ratio endpoints cover the continuum."""
    if any(type(x) is not Q or x<0 for x in (temp,loss,dm)) or type(dynamic) is not bool:
        raise ValueError("temperature, DM and energy debit need nonnegative rationals")
    theta=temp*KB_UP/J_MIN
    d=dm/J_MIN
    multipliers=(2,3,4,5,6,7,8,10,12,16,20,32,48,64,96,128,256) if d else (0,)
    rows=[]
    for key,pressures in geo.constants()["pressure"].items():
        beta=Q(key)
        for mul in multipliers:
            den=1-beta*theta-(Q(1,mul) if mul else 0)
            if den<=0:
                continue
            err=loss/J_MIN+Q(".177")*mul*d*d+(d*d/4 if dynamic else 0)
            choices=[]
            for r,p in zip((geo.LEFT,geo.RIGHT),pressures,strict=True):
                bulk=geo.at(r).bulk
                shift=(2+r)/8+err-bulk+theta*(Q(p)+beta*bulk)
                choices.append((shift/den,(2+r)/(2*den)))
            rows.append((beta,mul,tuple(choices)))
    return tuple(rows)


def threshold(temp,loss=Q(0),columns=1,*,dm=Q(0),dynamic=False):
    """The measured normalized work must strictly exceed this threshold."""
    if type(columns) is not int or columns<1:
        raise ValueError("target number of columns must be a positive integer")
    gap,end,short=geo.cost_floor()
    delta=gap if columns==1 else 1/(1/gap+2*max(8,columns-1)/(end+short))
    return min((max((x-delta)/y for x,y in lines),b,m)
               for b,m,lines in _comparisons(temp,loss,dm,dynamic))


def from_work(xi,temp,loss=Q(0),n=None,*,dm=Q(0),dynamic=False):
    """Test a dimensionless lower bound on field work at one field."""
    if type(xi) is not Q or xi<0:
        raise ValueError("need a nonnegative exact work bound")
    delta,beta,z=min((max(x-y*xi for x,y in lines),b,m)
                    for b,m,lines in _comparisons(temp,loss,dm,dynamic))
    if delta<0:
        raise ValueError("work exceeds the thermodynamic bound, check calibration and hypotheses")
    # On an infinite ladder, exact zero excess certifies every fixed length.
    if not delta and n is None:
        shape=dict(test="excluded",energy_excess_upper="0",rung_fraction_lower="1",
            rectangle_columns="every fixed length",rectangle_fraction_lower="1",
            depth_lower="unbounded",crossing_run_sites="every fixed length",
            split_rung_cost_lower=geo.down(geo.cost_floor()[0],9),
            window_fractions={str(k):"1" for k in TARGETS})
    else:
        shape=geo.shapes(delta,*geo.cost_floor(),n)
    return dict(normalized_work_lower=str(xi),pressure_beta=str(beta),dm_multiplier=z,**shape)


def sweep_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    eq=isinstance(data,dict) and data.get("mode")=="equilibrium"
    markers=("target_fields_T",) if eq else ("path_T","target_steps","polarization_change_lower")
    _keys(data,("schema","source","kind","normalization","assumptions","mode",
                "temperature_cap_K","debit_meV_per_spin","exchange_field_upper_T",
                "periodic_columns","bins","collinear_dm_cap_meV","refine_exchange_field",*markers))
    mode=data["mode"]
    if (data["schema"]!="qr-sweep/1" or mode not in MODES or
        data["kind"] not in ("measurement","fit","simulation","design") or
        data["normalization"]!="spin-pickup-common-gain" or
        not all(isinstance(data[k],str) and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("unsupported sweep or missing evidence description")
    temp,loss,scale=[number(data[k]) for k in ("temperature_cap_K",
                         "debit_meV_per_spin","exchange_field_upper_T")]
    dm=number(data["collinear_dm_cap_meV"])
    if min(dm,loss,temp)<0 or scale<=0 or ("bounded-heat" in mode and temp!=0):
        raise ValueError("check exchange field and thermal units, direct heat modes use zero entropy charge")
    change=Q(1) if eq else number(data.get("polarization_change_lower"))
    if not 0<change<=2:
        raise ValueError("dynamic sweep needs a positive change in P=2<Sz> of at most two")
    n=data["periodic_columns"]
    if n=="bulk":
        n=None
    elif type(n) is not int or n<16 or n%2:
        raise ValueError("use bulk or an even periodic ladder with at least 16 columns")
    if eq:
        bins,end=read_bins(data["bins"],True)
        fields=data["target_fields_T"]
        edges={number(row["field_T"][0]) for row in data["bins"]}|{end}
        if not isinstance(fields,list) or not fields:
            raise ValueError("need one or more target fields")
        fields=list(map(number,fields))
        if fields!=sorted(set(fields)) or not set(fields)<=edges:
            raise ValueError("choose distinct bin boundaries in increasing order")
        queries=[(b,b,None) for b in fields]
    else:
        bins,end,queries=read_path(data["bins"],data["path_T"],data["target_steps"],
                                   mode.endswith("-down"),change)
    refine=data["refine_exchange_field"]
    if type(refine) is not bool or (refine and (not eq or n is not None or end<=scale)):
        raise ValueError("field calibration requires a bulk isotherm ending above the prior cap")
    calibration=calibrate(bins,end,scale,temp,loss,dm) if refine else None
    effective=Q(calibration["upper_T"]) if refine else scale
    results=[]
    for field,cut,step in queries:
        lo,hi=centroid(bins,cut)
        # Nonpositive dynamic work still allows the polarized spectral cap.
        xi=max(Q(0),min(end,lo) if eq else lo*change)/effective
        results.append(dict(field_T=str(field),truncated_moment_T=[str(lo),str(hi)],
                         **from_work(xi,temp,loss,n,dm=dm,dynamic=not eq)))
        if step is not None:
            results[-1]["step"]=step
    result=dict(kind=data["kind"],mode=mode,source=data["source"],assumptions=data["assumptions"],
        claim="mixtures of states confined to individual legs at each target field",
        geometry="spin-half periodic ladders, J_leg >= 1.36 meV and r in [20/37, 21/34]",
        periodic_columns=data["periodic_columns"],temperature_cap_K=str(temp),
        debit_meV_per_spin=str(loss),exchange_field_upper_T=str(scale),
        collinear_dm_cap_meV=str(dm),field_calibration=calibration,
        polarization_change_lower=None if eq else str(change),
        exposure="The state at each field is tested separately. A common factor can extend outside a window.",
        results=results,input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if not eq:
        result.update(debit_scope="Covers W(high) minus W(target), additional work and any unbounded heat at every step.",
                      path_check="Time order, monotone segments and polarization span assumed or screened. Full dynamical feasibility unverified.")
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("sweep certificate mismatch")
    return result


def _plateau(end,prior,temp,loss,dm):
    """Upper bounds at high field on the unpolarized fraction and pressure loss."""
    gap=(2+geo.LEFT)*(end/prior-1)
    theta=temp*KB_UP/J_MIN
    d=dm/J_MIN
    p=Q(1,2)  # from equilibrium monotonicity and P(0)=0
    deficits=[]
    # -d sqrt(2p) >= -c p - d^2/(2c) for arbitrary bounded leg DM.
    for share in (1,2,4,6,7) if d else (0,):
        c=gap*share/8
        charge=d*d/(2*c) if c else Q(0)
        left=gap-c
        deficits.append(charge+(theta*_negative_exp(left/theta) if theta else 0))
        for a in (0,1,2,3,4,5,6,7,8,9,10,12,16,20,25,30,40):
            if left>theta*a:
                p=min(p,(loss/J_MIN+charge+theta*_negative_exp(Q(a)))/(left-theta*a))
    return p,min(deficits)


@lru_cache(None)
def _densities():
    """Test states with a partial band of mobile singlet rungs in a polarized ladder."""
    out=[]
    for i in range(1,101):
        rho=Q(i,200)  # flipped rungs per column
        s=rho-Q(5,3)*rho**3  # sin(pi rho)/pi >= rho - pi^2 rho^3 / 6
        cost=(rho-s+(rho*rho-s*s)/2)/2
        out.append((rho/2,cost))
    return tuple(out)


def calibrate(bins,end,prior,temp,loss,dm):
    """Can the measured area of the approach to polarization tighten B_*?

    This optional bulk-isotherm calculation needs a uniform spectral-width
    bound on all omitted interactions other than the displayed DM term.
    """
    if end<=prior or prior<=0 or min(temp,loss,dm)<0 or any(x<0 for a,b,c,x,y in bins):
        raise ValueError("invalid bulk calibration")
    p,e=_plateau(end,prior,temp,loss,dm)
    # Limit work for very large scans. Every individual comparison is valid.
    edges=sorted({left for left,a,b,x,y in bins})
    if len(edges)>96:
        edges=[edges[i*(len(edges)-1)//95] for i in range(96)]
    best=prior
    active=None
    candidates=[]
    for d,cost in _densities():
        den=d-(cost+loss/J_MIN+e)/(2+geo.LEFT)
        if den>0:
            candidates.append((d,den))
    for field in edges:
        # A = integral of (1-R)/2 with R=P/P_end.
        A=-_minimum([(-max(Q(0),hi-field)/2,x,y) for left,lo,hi,x,y in bins])
        area=A+(end-field-2*A)*p
        for d,den in candidates:
            v=(field*d+area)/den
            if v<best:
                best=v
                active=dict(field_T=str(field),spin_deficit=str(d),
                            relative_tail_upper_T=str(A),tail_upper_T=geo.up(area,10))
    if best<=0:
        raise ValueError("no positive exchange field consistent with these data")
    return dict(upper_T=str(min(prior,Q(geo.up(best,10)))),active=active,
        end_spin_deficit_upper=geo.up(p,10),end_energy_debit_upper_exchange_units=geo.up(e,12),
        condition="Bulk isotherm. The non-DM debit covers the entire omitted spectral width per spin.")


def study(dimpy):
    """Sensitivity to two a-axis Zeeman calibrations and three error budgets."""
    meta=json.loads((geo.DATA/"sweep.json").read_text())
    axis=meta["a_axis"]
    j0,j1=bounds(dimpy["leg_meV"])
    k0,k1=bounds(dimpy["rung_meV"])
    if j0<J_MIN or k0/j1<geo.LEFT or k1/j0>geo.RIGHT:
        raise ValueError("exchange intervals outside the geometry proof")
    mu0,mu1=bounds(axis["mu_B_meV_per_T"])
    intervals={}
    for key in ("esr_g","alternate_magnetization_g"):
        g0,g1=bounds(axis[key])
        intervals[key]=[geo.down((2*j0+k0)/(mu1*g1),7),geo.up((2*j1+k1)/(mu0*g0),7)]
    rows=[]
    for name,params in meta["scenarios"].items():
        loss,dm=map(Q,params)
        for temp in meta["temperature_caps_K"]:
            values={}
            for h in TARGETS:
                x,beta,m=threshold(Q(temp),loss,h,dm=dm)
                values[str(h)]=dict(must_exceed=geo.up(x,9),pressure_beta=str(beta),
                    dm_multiplier=m,centroid_T_above={k:geo.up(x*Q(b[1]),7)
                                                      for k,b in intervals.items()})
            y,_,_=threshold(Q(temp),loss,1,dm=dm,dynamic=True)
            rows.append(dict(scenario=name,temperature_cap_K=temp,targets=values,
                             dynamic_work_must_exceed=geo.up(y,9)))
    return dict(kind="field sweep design",inputs=meta,exchange_field_T=intervals,
                measured_work="unavailable",decision="unresolved",design=rows)
