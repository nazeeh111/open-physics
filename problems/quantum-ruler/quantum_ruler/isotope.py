"""What the nitrogen in the diamond register adds to the geometry.

All calculations use imaging labels 1..27. Index 28 stands for the
intrinsic nitrogen. Site labels have no meaning outside this specimen.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
import json

from . import lattice as lat, network as net
from .diamond import OBS as REGISTER, match, _fidelities
from .extent import sqrt_lower, sqrt_ceiling, _cross, _dot
from .geometry import DATA, down, up
from .spectra import _MISSING, _keys, bounds, require_report, same_json

N=28
OBS=json.loads((DATA/"isotope.json").read_text())
STEP=Q(lat.CAL["minimum_step_nm"])
WIDE={**lat.CAL,"rounding_multiple":"1.5"}
CORE=(19,18,6,N,9,12)
PATTERNS=((1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1))
SCENARIOS=("main","wide","single-1","single-0.55")


def verified_labels():
    pairing=match(REGISTER["imaging"])
    for length in (5,6,7):
        row=REGISTER["ghz_overlap"][length-2]
        if row["sites"][0]!="e":
            raise ValueError("wrong ancillary electron")
        found=tuple(N if key=="14N" else pairing[key]["site"] for key in row["sites"][1:])
        if found!=CORE[:length-1]:
            raise ValueError("preparation and imaging labels disagree")
    return True


def fidelity(length,errors=Q(2),bias=Q(".01")):
    if (type(length) is not int or length not in (3,4,5,6,7)
            or any(type(t) is not Q or t<0 for t in (errors,bias))):
        raise ValueError("unsupported preparation or uncertainty assumptions")
    verified_labels()
    row=REGISTER["ghz_overlap"][length-2]
    return _fidelities([s for k,s in row.items() if k!="sites"],errors,bias)[0]


def nitrogen(drift,which="two",coefficients=None):
    if which not in ("two","single"):
        raise ValueError("specify the nitrogen dataset")
    freq={f"{i}-{N}":v for i,m,p,v in OBS["links"]
          if (m!="-" and p!="-")== (which=="two")}
    if len(freq)!=(5 if which=="two" else 7):
        raise ValueError("check projection masks")
    cfg={**lat.CAL,"rounding_multiple":OBS["rounding_multiple"],
         "coefficient_band_Hz":coefficients or OBS["coefficient_band_Hz"],"frequencies":freq}
    return lat.constraints(drift,cfg)


def constraints(name,*,common=False):
    if name not in SCENARIOS:
        raise ValueError("unknown geometry assumptions")
    cal=net.complete(lat.CAL if name=="main" else WIDE)
    scales=["1540","1540"] if common else None
    if common:
        cal={**cal,"coefficient_band_Hz":["5355","5355"]}
    edges=lat.constraints(net.DRIFT,cal)
    edges.update(nitrogen(Q(OBS["additive_Hz"]),coefficients=scales))
    if name.startswith("single-"):
        edges.update(nitrogen(Q(name.split("-")[1]),"single",scales))
    return edges


def check(points,cs):
    """Check a complete placement, including absence of a spin at the vacancy."""
    if not isinstance(points,list) or len(points)!=N:
        raise ValueError("need 27 carbon sites followed by the nitrogen")
    for v in points:
        if (not isinstance(v,(tuple,list)) or len(v)!=3
                or any(type(x) is not int for x in v)
                or len({z%2 for z in v})!=1 or sum(v)%4!=3*(v[0]%2)):
            raise ValueError("off-lattice spin")
    for i,j in combinations(range(1,N+1),2):
        d=lat._difference(points[i-1],points[j-1])
        if not lat._allowed(*d,lat._measure(cs,i,j)):
            raise ValueError(f"invalid pair {i}-{j}")
    vacancy=tuple(t+(1-2*(t%2)) for t in points[-1])
    if any(tuple(k)==vacancy for k in points):
        raise ValueError("occupied vacancy")
    return True


def squared_band(u,coefficient=None):
    d=lat._square(u)
    if not d:
        raise ValueError("coincident spins")
    f=Q((sum(u)**2-d)**2,d**5)
    return tuple(Q(t)**2*f for t in (coefficient or OBS["coefficient_band_Hz"]))


def hz(u,coefficient=None):
    l,h=squared_band(u,coefficient)
    return [down(sqrt_lower(l,14),9),up(sqrt_ceiling(h,14),9)]


def tetra(points):
    """Six times the oriented volume, and three dual slopes, in lattice units.

    The slope for sign vector h realizes the centered values h_i/2 up to
    an additive constant. No crystallographic best fit is used.
    """
    if len(points)!=4:
        raise ValueError("need four sites")
    r=[lat._difference(v,points[3]) for v in points[:3]]
    cols=[_cross(r[i-2],r[i-1]) for i in range(3)]
    det=_dot(r[0],cols[0])
    if not det:
        return 0,[]
    slopes=[]
    for h in PATTERNS:
        beta=[(t-h[-1])//2 for t in h[:3]]
        u=tuple(sum(beta[i]*cols[i][d] for i in range(3)) for d in range(3))
        if any(_dot(u,a)!=b*det for a,b in zip(r,beta,strict=True)):
            raise ArithmeticError("invalid inverse geometry")
        slopes.append(tuple(Q(x,det) for x in u))
    return det,slopes


def _fmt_length(square):
    return down(sqrt_lower(Q(square)*STEP**2,15),8)


def shape(tuples,indices):
    """Minimize length and thickness separately and name one attaining row for each."""
    if not tuples:
        raise ValueError("empty geometry")
    rows=[lat._width(tuple(P[i] for i in indices)) for P in tuples]
    result={"sites":[CORE[i] for i in indices]}
    for i,key in enumerate(("width","diameter")):
        val,j=min((row[i],j) for j,row in enumerate(rows))
        result[key]=dict(squared_steps=str(val),lower_nm=_fmt_length(val),example=j)
    return result


def summary(rows,nerrors=Q(2),bias=Q(".01")):
    """rows holds projections onto the six nuclear sites used in the 7-qubit run."""
    if not rows:
        raise ValueError("no admitted geometries")
    regs=[]
    for size in (5,6,7):
        f=fidelity(size,nerrors,bias)
        h=shape(rows,range(size-1))
        regs.append(dict(qubits=size,overlap_min=str(f),genuine_weight_lower=down(max(0,2*f-1),8),
                         **h))
    geometries=[tetra(row[:4]) for row in rows]
    min_vol,index=min((abs(d),i) for i,(d,slopes) in enumerate(geometries))
    costs=[]
    if min_vol:
        for j,h in enumerate(PATTERNS):
            norms=[lat._square(d[j]) for det,d in geometries]
            high=max(norms)
            costs.append(dict(signs=list(h),norm_squared_max_steps=str(high),
                              gradient_upper_per_nm=up(sqrt_ceiling(high,14)/STEP,7),
                              example=norms.index(high)))
    subsets=[]
    for group in combinations(range(6),4):
        info=shape(rows,group)
        info["nonflat"]=Q(info["width"]["squared_steps"])>0
        subsets.append(info)
    triangle=set()
    for row in rows:
        v=tuple(row[CORE.index(i)] for i in (6,9,N))
        triangle.add(tuple((lat._square(lat._difference(a,b)),sum(lat._difference(a,b))**2)
                           for a,b in combinations(v,2)))
    return dict(registers=regs,nonflat_quartets=sum(s["nonflat"] for s in subsets),
        quartets=subsets,rigid_triangle_signatures=[[list(k) for k in t] for t in sorted(triangle)],
        tetrahedron=dict(abs_det_min_steps=min_vol,volume_lower_nm3=down(min_vol*STEP**3/6,10),
                         example=index,patterns=costs))


def file_digest(name):
    return sha256((DATA/name).read_bytes()).hexdigest()


def proof():
    """Read proof inputs that are rebuilt by tools.verify isotopes."""
    doc=json.loads((DATA/"isotope_proof.json").read_text())
    if doc["schema"]!="qr-isotope-proof/1" or doc["sites"]!=list(CORE):
        raise ArithmeticError("unexpected isotope ledger")
    for name in ("frequencies.json","diamond.json","isotope.json","embedding.json"):
        if file_digest(name)!=doc["inputs"][name]:
            raise ValueError("rerun the isotope proof for changed measurements")
    return doc


def project(case):
    """Six-site projections, in the same order as the complete witnesses."""
    return [tuple(tuple(points[i-1]) for i in CORE) for points in case["witnesses"]]


def _old_band(i):
    """Squared physical frequency interval before the coefficient is divided out."""
    u=lat._measure(nitrogen(Q(OBS["additive_Hz"])),i,N)
    if u is None:
        return None
    a,b=map(Q,OBS["coefficient_band_Hz"])
    return Q(u[0],u[1])*b*b,Q(u[2],u[3])*a*a


def select(rows,limits):
    """Intersect new true-magnitude intervals with the previous evidence.

    The extra edges involve only retained nuclei. The same physical coupling
    must satisfy old and new intervals, with coefficients independent by edge.
    """
    if not limits or not set(limits)<=set(CORE)-{N}:
        raise ValueError("supply nitrogen contacts within the six-site set")
    # A failed contact may short-circuit a row. Check every input before
    # the first candidate, even if an earlier contact eliminates all rows.
    for site,(lo,hi) in limits.items():
        if type(site) is not int or type(lo) is not Q or type(hi) is not Q or not 0<=lo<=hi:
            raise ValueError("invalid magnitude interval")
    priors={i:_old_band(i) for i in limits}
    selected=[]
    for j,row in enumerate(rows):
        for site,(lo,hi) in limits.items():
            d=lat._difference(row[CORE.index(site)],row[CORE.index(N)])
            a,b=squared_band(d)
            prior=priors[site]
            if prior:
                a,b=max(a,prior[0]),min(b,prior[1])
            if max(a,lo*lo)>min(b,hi*hi):
                break
        else:
            selected.append(j)
    return selected


def isotope_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","source","kind","assumptions","normalization","profile","records"))
    profile=data["profile"]
    if (data["schema"]!="qr-isotope/1" or data["kind"] not in ("measurement","design","simulation")
        or data["normalization"]!="ideal-dipolar-magnitude-Hz" or profile not in ("main","wide")
        or not all(isinstance(data[k],str) and data[k].strip() for k in ("source","assumptions"))
        or not isinstance(data["records"],list) or not data["records"]):
        raise ValueError("expected calibrated nitrogen contacts and joint uncertainty assumptions")
    limits={}
    for row in data["records"]:
        _keys(row,("carbon","true_Hz"))
        i=row["carbon"]
        if type(i) is not int or i in limits:
            raise ValueError("give a single interval per numerical carbon label")
        limits[i]=bounds(row["true_Hz"])
    case=proof()["cases"][profile]
    rows=project(case)
    ids=select(rows,limits)
    out=dict(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
             profile=profile,proof_sha256=file_digest("isotope_proof.json"),
             input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
             status="compatible" if ids else "inconsistent",before=len(rows),after=len(ids),
             witness_indices=ids,site_order=list(CORE),geometry=None,
             scope="Lattice centers under one joint calibration. No state inference or confidence level from coupling data alone.")
    if ids:
        s=summary([rows[j] for j in ids])
        for row in s["registers"]:
            for key in ("overlap_min","genuine_weight_lower"):
                del row[key]
        out["geometry"]=s
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("nitrogen contact report mismatch")
    return out


def profile(name,errors=Q(2),bias=Q(".01")):
    if name not in SCENARIOS:
        raise ValueError("unknown geometry profile")
    doc=proof()
    case=doc["cases"][name]
    rows=project(case)
    result=summary(rows,errors,bias)
    keys=set()
    for reg in result["registers"]:
        keys.update(reg[key]["example"] for key in ("width","diameter"))
    keys.add(result["tetrahedron"]["example"])
    keys.update(s["example"] for s in result["tetrahedron"]["patterns"])
    return dict(profile=name,sites=list(CORE),distinct=len(rows),pairs=case["pair_count"],
        fixed_scales=len(case["fixed_scale_indices"]),examples={str(j):[list(t) for t in rows[j]] for j in sorted(keys)},
        printed_errors=str(errors),absolute_bias=str(bias),**result)


def study():
    doc=proof()
    rows=project(doc["cases"]["wide"])
    spectra={}
    for i in CORE:
        if i!=N:
            spectra[str(i)]=sorted({tuple(hz(lat._difference(row[CORE.index(i)],row[CORE.index(N)])))
                                    for row in rows},key=lambda v:Q(v[0]))
    pred=json.loads((DATA/"withheld.json").read_text())
    if pred["proof_sha256"]!=file_digest("isotope_proof.json"):
        raise ArithmeticError("rerun the withheld-pair search")
    def strip(r):
        return {k:v for k,v in r.items() if k!="example"}
    return dict(kind="conditional reconstruction from printed measurements",sites=list(CORE),
        contact_pairs=[strip(s) for s in pred["two_contact_designs"]],calibration=pred["calibration"],
        omit_predictions={k:[strip(v) for v in r["predictions"]] for k,r in
                          {**pred["cases"],"1+2":pred["paired_control"]}.items()},
        nitrogen=N,step_floor_nm=str(STEP),proof_sha256=file_digest("isotope_proof.json"),
        controls={k:v for k,v in doc["controls"].items() if k!="high_drift_witness"},
        profiles={name:profile(name) for name in SCENARIOS},
        wide_predictions_Hz={k:[list(s) for s in v] for k,v in spectra.items()},
        links=OBS["links"])
