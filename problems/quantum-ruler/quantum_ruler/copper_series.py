"""Traceable comparisons for the seven-point copper nitrate table.

The warm-only inference is independent of the stronger hypothesis tested
by endpoint_audit. The latter never generates an entanglement verdict.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json

from . import bridges as br, pair_heat
from .archive import _read
from .geometry import DATA,up,down
from .spectra import _MISSING,_keys,bounds,number,require_report,same_json

CAPS=json.loads((DATA/"heat.json").read_text())
SOURCE=json.loads((DATA/"inputs.json").read_text())["copper_nitrate"]
ZERO=Q(0)
ONE=Q(1)
QUARTER=Q(1,4)


def check_notebook(raw):
    """Only parse pinned JSON and text. Never execute upstream code."""
    if sha256(raw).hexdigest()!=CAPS["notebook_sha256"]:
        raise ValueError("unrecognized notebook revision")
    obj=json.loads(raw)
    i=CAPS["cell_index"]
    cell=obj['cells'][i]
    text="".join(cell["source"])
    if cell["cell_type"]!="code" or sha256(text.encode()).hexdigest()!=CAPS["cell_sha256"]:
        raise ValueError("unrecognized two-tangle cell")
    if "max" not in "".join(obj['cells'][i-1]['source']):
        raise ValueError("missing positive part in displayed formula")
    return dict(sha256=CAPS["notebook_sha256"],zero_based_cell=i,source_sha256=CAPS["cell_sha256"])


def transcription(y,err,multiplier):
    if not (all(type(v) is Q for v in (y,err,multiplier)) and ZERO<=y<=Q(3,4)
            and min(err,multiplier)>=0):
        raise ValueError("invalid digitized values")
    # Keep the displayed scale fixed only for this formula comparison.
    c=2*(2*abs(y/3)-abs(QUARTER-y/3))
    limit=lambda v:max(ZERO,2*min(Q(3,4),v)-Q(1,2))**2
    return dict(uncapped_expression=str(c),square_without_clipping=[down(c*c,12),up(c*c,12)],
        corrected_pair_square=[down(limit(y),12),up(limit(y),12)],
        corrected_at_fixed_scale=[down(limit(y-multiplier*err),12),up(limit(y+multiplier*err),12)])


def _gain(warm,rows,drift,temperature,exchange,budget,mode,extra):
    if not (type(warm) is int and len(rows)>1 and 0<=warm<len(rows)
            and type(drift) is Q and ZERO<=drift<1):
        raise ValueError("give a valid reference index and relative variation below one")
    if not all(type(a) is Q and type(b) is Q and 0<a<=b for a,b in rows):
        raise ValueError("the series requires strictly positive magnitude intervals")
    f,u,c,_=pair_heat.evaluate(temperature,exchange,budget,extra,mode=mode)
    lo,hi=rows[warm]
    base_l=max(ZERO,(f-QUARTER)/hi)
    base_h=(u-QUARTER)/lo
    top=min([base_h]+[Q(3,4)/(l*(1-drift)) for i,(l,h) in enumerate(rows) if i!=warm])
    z=pair_heat.summarize(temperature,exchange,budget,extra,mode=mode)
    out=dict(reference_index=warm,reference_model=z,relative_scale_allowance=str(drift),
        fraction_unit="matched sampling weight, equivalent to a bond fraction only for equal weights",
        reference_scale_lower=down(base_l,12),reference_scale_upper=up(top,12),rows=[])
    if top<=0 or base_l>top:
        out["status"]="inconsistent"
        return out
    for i,(l,h) in enumerate(rows):
        a,b=(ONE,ONE) if i==warm else (1-drift,1+drift)
        lower,upper=base_l*a*l,min(Q(3,4),top*b*h)
        if i==warm:
            lower=max(lower,f-QUARTER)
            upper=min(upper,u-QUARTER)
        if lower>upper:
            raise ArithmeticError("empty gain projection")
        init=max(ZERO,2*lower-Q(1,2))
        if i==warm and init>c:
            raise ArithmeticError("inconsistent thermal pair bounds")
        out['rows'].append(dict(magnitude=[down(lower,10),up(upper,10)],
              mean_concurrence_lower=down(init,10),
              fraction_entangled_then_separable_lower=down(init if i!=warm and not c else ZERO,10),
              mean_decrease_lower=down(init-c,10) if i!=warm else None))
    out.update(status="reference pairs separable" if not c else "reference separability open")
    return out


def series_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","normalization","reference_index",
          "temperature_windows_K","reported_magnitudes","relative_scale_allowance",
          "reference_exchange_meV","reference_budget_meV","reference_extra_width_meV","mode"))
    if (data["schema"]!="qr-series/1" or data["kind"] not in ("measurement","fit","summary","design","simulation")
        or data["normalization"]!="negative-spin-dot-per-matched-pair"
        or not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))
        or type(data["reference_index"]) is not int
        or type(data["temperature_windows_K"]) is not list or type(data["reported_magnitudes"]) is not list):
        raise ValueError("declare a paired series with the stated local calibrations")
    temps=[bounds(x) for x in data["temperature_windows_K"]]
    i=data["reference_index"]
    if (not 0<=i<len(temps) or len(temps)!=len(data["reported_magnitudes"])
        or not all(l>0 and (j==i or h<temps[i][0]) for j,(l,h) in enumerate(temps))):
        raise ValueError("need positive temperature intervals below the common warm reference")
    out=_gain(i,[bounds(v) for v in data["reported_magnitudes"]],number(data["relative_scale_allowance"]),
        temps[i],bounds(data["reference_exchange_meV"]),number(data["reference_budget_meV"]),
        data["mode"],number(data["reference_extra_width_meV"]))
    out.update(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
        temperature_windows_K=data["temperature_windows_K"],
        scope="Only the warm reference uses a thermal model. The row bounds concern the same matching under common sampling weights. Gain consistency is a necessary screen.",
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("series report mismatch")
    return out


def table(folder,multiplier=Q(2)):
    t,y,e=_read(folder,SOURCE,CAPS["series"])
    if len(t)!=7 or len(y)!=len(t) or len(e)!=len(t) or multiplier<0:
        raise ValueError("require seven temperatures and a nonnegative error multiplier")
    width=Q(CAPS["temperature_allowance_K"])
    windows=[(v-width,v+width) for v in t]
    rows=[(a-multiplier*b,a+multiplier*b) for a,b in zip(y,e,strict=True)]
    if not all(0<a<=b for a,b in rows):
        raise ValueError("magnitude intervals must be strictly positive")
    return windows,rows,y,e


def example(folder):
    windows,rows,_,_=table(folder)
    j,l=pair_heat.model_inputs("dispersion")
    return dict(schema="qr-series/1",kind="fit",
        source="Pinned CopperNitrate_SdotS.dat, revision "+SOURCE["commit"]+
               ". Two listed errors per magnitude and a warm reference only.",
        assumptions="Same physical pairs and sampling weights across rows. Unknown positive gain. At the warm point alone assume equilibrium, the strong exchange interval and a 0.324 meV spectral diameter cap on the contacts of each selected dimer. No lower temperature Hamiltonian or spin symmetry assumed.",
        normalization="negative-spin-dot-per-matched-pair",reference_index=len(rows)-1,
        temperature_windows_K=[[str(a),str(b)] for a,b in windows],
        reported_magnitudes=[[str(a),str(b)] for a,b in rows],
        relative_scale_allowance="0",reference_exchange_meV=list(map(str,j)),
        reference_budget_meV=str(2*l),reference_extra_width_meV="0",mode="width")


def _cold_limit(name):
    """The four-dimer free energy debit is checked by tools.heat_bounds."""
    cfg=CAPS["profiles"][name]
    s=br.TABLE["scenarios"][name]
    j0,_,_,k,r,_=br._weights(s)
    v=Q(cfg["block_cost_meV"])
    j=Q(cfg["block_triplet_meV"])
    residual=j0-2*k*br.COEFF-br.OTHER_RESERVE[1] if r else ZERO
    debit=Q(s['other_debits_meV'][1]) if r else ZERO
    spare=j0-residual-j
    if spare<=0:
        raise ArithmeticError("nonpositive triplet reserve")
    q=(debit+v-2*br.trial(s))/spare
    if not 0<q<QUARTER:
        raise ArithmeticError("check the dimer free energy coefficients")
    return Q(3,4)-q,dict(reserve_meV=str(spare),triplet_ceiling=up(q,12),block_cost_meV=str(v),
                         residual_cost_meV=str(debit),magnitude_floor=down(Q(3,4)-q,12))


def endpoint_audit(folder,profile,multiplier=Q(2)):
    windows,rows,y,e=table(folder,multiplier)
    if windows[0][1]>Q(CAPS["maximum_cold_K"]):
        raise ValueError("the first row exceeds the checked cold temperature")
    cold,detail=_cold_limit(profile)
    j,l=pair_heat.model_inputs(profile)
    _,f1,_,proof=pair_heat.evaluate(windows[-1],j,l,mode="exchange")
    warm=f1-QUARTER
    lower=cold/rows[0][1]
    upper=warm/rows[-1][0]
    needed=(cold*y[-1]-warm*y[0])/(cold*e[-1]+warm*e[0])
    return dict(profile=profile,multiplier=str(multiplier),
        cold=detail,warm_magnitude_ceiling=up(warm,12),warm_budget=proof,
        cold_scale_lower=down(lower,12),warm_scale_upper=up(upper,12),
        scale_ratio_lower=down(lower/upper,12),
        minimum_error_multiplier_for_overlap=down(max(ZERO,needed),10),
        status="incompatible" if lower>upper else "open",
        scope="Endpoint audit only. No entanglement inference from contradictory premises.")


def study(folder):
    mult=Q(CAPS["multiplier"])
    windows,rows,y,e=table(folder,mult)
    cases={}
    for name in CAPS["profiles"]:
        j,l=pair_heat.model_inputs(name)
        records=[]
        for mode,drift,extra in (("width",ZERO,ZERO),("width",Q(".1"),ZERO),
                                 ("width",ZERO,Q(".05")),("exchange",ZERO,ZERO)):
            records.append(_gain(6,rows,drift,windows[6],j,2*l if mode=="width" else l,mode,extra))
        cases[name]=dict(reference_only=records,
                  audit=[endpoint_audit(folder,name,q) for q in (mult,Q(3))])
    return dict(kind="pinned table, separate calibration and model checks",
        sources=CAPS["sources"],data_sha256=SOURCE["data_sha256"][CAPS["series"]],
        notebook_sha256=CAPS["notebook_sha256"],
        central_pair_squares=[transcription(a,b,mult) for a,b in zip(y,e,strict=True)],
        temperature_windows_K=[[down(l,5),up(h,5)] for l,h in windows],
        results=cases)
