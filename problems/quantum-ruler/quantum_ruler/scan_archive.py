"""Replay the processed copper-nitrate point scan and two thermal alternatives.

The alternatives are spin systems for one sequence of Fourier signs. They
do not purport to describe the material's structure or exchange network.
"""
from fractions import Fraction as Q
from pathlib import Path
import json

from .archive import _read
from .geometry import DATA, down, up
from .scan import AXIS, TRACE, SCHEMA, UNITS, decay, gaussian, report

CONFIG=json.loads((DATA/"inputs.json").read_text())["copper_nitrate"]
FILE="CopperNitrate_Swq_2pid.dat"
DIGEST=CONFIG["data_sha256"][FILE]
SOURCE=("Tennant et al., Phys. Rev. B 67, 054414, processed in the Scheie et al. "
        "tutorial, arXiv:2409.15249. "+FILE+", SHA-256 "+DIGEST)
ASSUME=("Sensitivity analysis on point samples in the published normalization. "
        "Common momentum response and gain. The resolution and total error "
        "allowances need independent confirmation. The thermal identity assumes "
        "equilibrium and the specified spin-half response on both energy signs.")
# Dimensionful weights in meV. A search only proposes the values.
WEIGHTS=[[i,str(Q(w,10**9))] for i,w in [
    (9,32290923),(11,51674543),(12,6099546),(13,49157564),(15,49637901),
    (17,47013081),(26,56953420),(28,49969644),(29,21044763),(31,66903273)]]
GUARD=[7,"0.0003"]
TRIPLES=[[2,3,4,8],[1,3,5,39],[8,11,12,-36]]
FILTERS=[
    (".03686",("-24.01956518","2.77168805","-1.54689577","1.02270313","-1.05962705")),
    (".038",("-24.87079456","3.03747473","-1.58108039",".43779581","-.33067906"))]
FILTER_ROWS=(8,11,12,15,16)
USED=sorted({j for t in TRIPLES for j in t[:3]}|{i for i,w in WEIGHTS}|{GUARD[0]}|set(FILTER_ROWS))


def read(folder):
    rows=_read(Path(folder),CONFIG,FILE)
    if (len(rows)!=68 or any(len(row)!=3 or row[2]<=0 for row in rows)
        or any(l[0]>=r[0] for l,r in zip(rows,rows[1:]))):
        raise ValueError("expected 68 ordered point estimates with listed uncertainties")
    return rows


def make(rows,gain=Q(".90"),errors=Q(3),sigma=Q(".030"),bad=1,response=TRACE,radius=Q(0)):
    if any(type(z) is not Q or z<0 for z in (gain,errors,sigma,radius)):
        raise ValueError("exact nonnegative gain, multiplier and width required")
    # Retain only the endpoints used in the proof, rounding outwards.
    samples=[]
    for i in USED:
        x,y,e=rows[i-1]
        samples.append([i,str(x),down(y-errors*e,8),up(y+errors*e,8)])
    filters=[dict(sigma_meV=s,coefficients=[[i,c] for i,c in zip(FILTER_ROWS,cs)])
             for s,cs in FILTERS]
    return dict(schema=SCHEMA,kind="fit",source=SOURCE,normalization=UNITS,
                assumptions=ASSUME+" Total error up to "+str(errors)+" times each listed error.",
                gain_lower=str(gain),temperature_max_K=".35",response=response,bad_rows=bad,
                sigma_meV=[str(sigma),".05"],center_error_meV=".010",
                cuts_meV=[".07",".18",".30"],samples=samples,
                weights=[list(it) for it in WEIGHTS],guard=[7,".0004"] if radius else list(GUARD),
                triples=[list(t) for t in TRIPLES],sample_error_meV=str(radius),separators=filters)


def example(folder):
    return make(read(folder))


# Frequencies and positive-energy areas (table scale). These are proposed
# finite *completions*, not estimates of excitation lines. The second choice
# widens the response near 0.8 meV. Both use a 0.030 meV standard deviation
# below 0.65 meV. An unused fraction can be placed at 3 meV.
LINES={
    "interior":[(".396",".23375776790"),(".39625",".23635890314"),
        (".45275",".03277932819"),(".453",".07092973007"),(".58975",".00544404240"),
        (".590",".00056204309"),(".76875",".00071874330"),(".79875",".00144343123"),
        (".8365",".00049597773"),(".87875",".00322937138")],
    "above":[(".4008",".06186680836"),(".4009",".46840534231"),
        (".4675",".03744527215"),(".4676",".01473068918"),(".7984",".00163557702"),
        (".8788",".00303605628")],
    "shifted":[(".402",".342051660"),(".40225",".190705898"),(".47825",".015664881"),
        (".4785",".026403629"),(".702",".001848892"),(".7145",".000406873"),
        (".8255",".002765840"),(".87725",".002817835")],
    "edge":[(".40075",".27625554876"),(".401",".25376168997"),
            (".46725",".01916199861"),(".4675",".03321643784"),
            (".7985",".00163967082"),(".87875",".00303950538")],
    "constant":[("0.3835","0.1171204283"),("0.38375","0.1830916818"),
        ("0.42775","0.2205061627"),("0.428","0.0060435053"),
        ("0.47725","0.0253937758"),("0.4775","0.0059067886"),
        ("0.797","0.0001511773"),("0.79725","0.0012664646"),
        ("0.87","0.0022515813"),("0.87025","0.0004273174")],
    "variable":[("0.3835","0.113162421"),("0.38375","0.1870667687"),
        ("0.42775","0.215650386"),("0.428","0.0108660947"),
        ("0.47725","0.0254745713"),("0.4775","0.0058078144"),
        ("0.7935","0.0000956805"),("0.79375","0.0004586041"),
        ("0.85625","0.0041522896")]}


def completion(rows,n,gain,profile):
    """Enclose site fractions and all measured samples including thermal tails."""
    if n not in (2,4) or type(gain) is not Q or gain<=0 or profile not in LINES:
        raise ValueError("choose a thermal profile, block size and positive gain")
    c=Q(n+4,12)
    cap=2**n-1
    elastic=Q(2**n,4)/c-2
    low=Q({"edge":".03685","above":".03686","shifted":".03686",
           "interior":".034"}.get(profile,".030"))
    budget=Q({"interior":"2.5","above":"3.5","shifted":"2.5"}.get(profile,"3"))
    shifts=({k:Q(".0015")*(1 if k in (11,12,16,26,27,28,29,30) else -1)
             for k in (5,8,11,12,15,16,26,27,28,29,30,31)}
            if profile=="shifted" else {})
    high=Q(".0425") if profile=="variable" else low
    occupied=Q(0)
    lines=[]
    for w,s in LINES[profile]:
        w,s=Q(w),Q(s)
        sigma=low if w<Q(".65") else high
        # A common temperature of 300 mK. Use only the upper thermal tail.
        q=decay(w/(Q(".086174")*Q(".30")))
        lines.append((w,s,sigma,q))
        occupied+=gain*s*(1+cap*q)/c
    if occupied>1:
        raise ValueError("thermal populations would require more than the available sites")
    residuals=[]
    excluded_lower=Q(0)
    for i,(x,y,err) in enumerate(rows,1):
        x+=shifts.get(i,0)
        lower=upper=Q(0)
        for w,s,sigma,q in lines:
            lower+=s*gaussian(x-w,sigma,False)
            upper+=s*(gaussian(x-w,sigma)+q*gaussian(x+w,sigma)
                      +q*elastic*gaussian(x,sigma))
        # The remainder has weight <=1 and partition denominator >=1.
        q=decay(3/(Q(".086174")*Q(".30")))
        upper+=c/gain*(gaussian(x-3,high)+q*(gaussian(x+3,high)+elastic*gaussian(x,high)))
        residuals.append(max(upper-y,y-lower)/err)
        if i==3:
            excluded_lower=max(Q(0),y-upper,lower-y)/err
    max_good=max(v for j,v in enumerate(residuals,1) if j!=3)
    if max_good>=budget or excluded_lower<=budget:
        raise ArithmeticError("completion outside the specified exception model")
    return dict(response=profile,spins_per_block=n,gain=str(gain),
                sigma_floor_meV=str(low),error_multiple=str(budget),
                coordinate_shifts_meV={str(i):str(dx) for i,dx in shifts.items()},
                occupied_upper=up(occupied,9),other_rows=len(rows)-1,
                worst_retained_in_listed_errors_upper=up(max_good,8),exception_row=3,
                exception_residual_lower=down(excluded_lower,8))


def reproduce(folder):
    rows=read(folder)
    certificates=[]
    for profile,gain in (("constant",Q(".8894")),("variable",Q(".8885"))):
        for size,g in ((2,gain),(4,Q(1))):
            certificates.append(completion(rows,size,g,profile))
    certificates.append(completion(rows,4,Q(1),"edge"))
    # Feasibility witnesses for the remaining positive atlas profiles.
    for name in ("interior","above","shifted"):
        certificates.append(completion(rows,4,Q("1.10"),name))
    reference=report(make(rows))
    if (reference["possible_exceptions"]!=[3] or reference["depth_lower"]<4
        or Q(reference["fisher_per_gain_lower"])<=Q("2.24766")):
        raise ArithmeticError("weakened lower bound")
    return dict(table_sha256=DIGEST,rows=len(rows),negative_central=sum(y<0 for x,y,e in rows),
                selected_rows=USED,certificate=reference,completions=certificates,
                no_exceptions=report(make(rows,bad=0)),
                wider_floor=report(make(rows,sigma=Q(".03686"))),
                coordinate_allowance=report(make(rows,radius=Q(".0015"))),
                one_component=report(make(rows,response=AXIS)))


def study(folder):
    """Profiles for the atlas. Vary gain exactly in the browser after reduction."""
    rows=read(folder)
    errors=("2","2.5","3","3.5","4")
    widths=(".030",".034",".03686")
    offsets=("0",".0015")
    by_error=[make(rows,errors=Q(m),radius=Q(z)) for z in offsets for m in errors]
    cases=[]
    for inp in by_error:
        group=[]
        for sigma in widths:
            pair=[]
            for bad in (0,1):
                cfg=dict(inp,sigma_meV=[sigma,".05"],bad_rows=bad)
                r=report(cfg)
                pair.append({k:v for k,v in r.items() if k in
                             ("contradictions","possible_exceptions","reason","status",
                              "exact_slope","gain_to_exceed_two","fisher_per_gain_lower")})
            group.append(pair)
        cases.append(group)
    replay=reproduce(folder)
    for index,(inp,group) in enumerate(zip(by_error,cases,strict=True)):
        # Each allowed gain in the interactive test is a LOWER bound.
        # A completion at 1.10 therefore works for every offered gain.
        m=Q(errors[index%len(errors)])
        for sigma,pair in zip(widths,group,strict=True):
            for bad,r in enumerate(pair):
                if "exact_slope" not in r:
                    continue
                def compatible(c):
                    return (bad==1 and Q(c["gain"])>=Q("1.10") and
                        Q(c["error_multiple"])<=m and Q(c["sigma_floor_meV"])>=Q(sigma) and
                        all(abs(Q(v))<=Q(inp["sample_error_meV"])
                            for v in c["coordinate_shifts_meV"].values()))
                if not any(compatible(c) for c in replay["completions"]):
                    raise ArithmeticError("no spin-system control for this scan profile")
    return dict(inputs=by_error,errors=errors,widths=widths,offsets=offsets,profiles=cases,
                axes=[TRACE,AXIS],completions=replay["completions"],
                source="https://github.com/asche1/EntanglementWitnessesTutorial/blob/"
                       +CONFIG["commit"]+"/CopperNitrate_dimer/"+FILE)
