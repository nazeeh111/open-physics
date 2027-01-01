"""Exhaustive extension of measured carbon placements to the nitrogen.

There is one retained joint completion per distinct tuple on the six target
nuclei. No count in this file is a probability or a fit quality.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
import argparse

from quantum_ruler import lattice as lat, network as net, isotope as iso
from quantum_ruler.isotope import N, CORE, WIDE
from quantum_ruler.extent import sqrt_lower, sqrt_ceiling
from quantum_ruler.geometry import DATA, down, up
from quantum_ruler.spectra import same_json


def carbon_seeds(wide):
    """No symmetry reduction beyond that of the existing carbon proof."""
    cal=WIDE if wide else lat.CAL
    counts,states=lat.placements(net.DRIFT,cal)
    prior=json.loads((DATA/"embedding.json").read_text())
    expected=(prior["extra_rounding"] if wide else prior)["counts"]
    if counts!=expected or not states:
        raise ArithmeticError("carbon placement mismatch")
    return states


def vacancy(pos):
    return tuple(v+(1-2*(v%2)) for v in pos)


def add_nucleus(states,cs):
    # Carbon 13 is a marker assigned later. Exactly the four other N links
    # constrain nitrogen at this stage. Filter all additional collisions.
    early=tuple(sorted(i for i in states[0] if lat._measure(cs,i,N)))
    if early!=(1,2,6,9):
        raise ArithmeticError("check the nitrogen neighborhood")
    cache={}
    expanded=[]
    for part in states:
        boundary=tuple(part[i] for i in early)
        if boundary not in cache:
            cache[boundary]=list(lat._extensions(N,dict(zip(early,boundary,strict=True)),cs))
        for n in cache[boundary]:
            v=vacancy(n)
            if n not in part.values() and v not in part.values():
                expanded.append({**part,N:n,N+1:v})
    return expanded


def _projection(part):
    return tuple(part[i] for i in CORE)


def _accept(part,cs):
    return all(lat._allowed(*lat._difference(part[i],part[j]),lat._measure(cs,i,j))
               for i,j in combinations((k for k in part if k<=N),2))


def solve(name,base):
    cs=iso.constraints(name)
    fixed=iso.constraints(name,common=True)
    search=net.extension_solver(range(1,N+1),cs)
    common=net.extension_solver(range(1,N+1),fixed)
    if name.startswith("single-"):
        # Previous projection already exhausts the dual-projection graph.
        # Only early sites are reused. All markers are fitted anew.
        live=[p for p in base if _accept(p,cs)]
    else:
        live=add_nucleus(base,cs)
    counts=[len(live)]
    for block in net.SCREENS:
        live=[p for p in live if search(p,block) is not None]
        counts.append(len(live))
    projections={}
    shared=set()
    feasible=[]
    for p in live:
        w=search(p,net.ORDER)
        if w is None:
            continue
        feasible.append(p)
        key=_projection(p)
        if key in shared:
            continue
        if _accept(p,fixed):
            w0=common(p,net.ORDER)
            if w0 is not None:
                w=w0
                shared.add(key)
        points=[list(w[i]) for i in range(1,N+1)]
        iso.check(points,fixed if key in shared else cs)
        projections[key]=points
    counts.append(len(feasible))
    keys=sorted(projections)
    if not keys:
        raise ArithmeticError("empty geometry branch")
    return dict(pair_count=len(cs),survivors=counts,distinct=len(keys),
                fixed_scale_indices=[j for j,k in enumerate(keys) if k in shared],
                witnesses=[projections[k] for k in keys],
                **iso.summary(keys)),feasible


def robust():
    """Exclude the old exceptional plane using two further isotope edges."""
    old=json.loads((DATA/"embedding.json").read_text())["extra_rounding"]["network"]
    scan=old["one_bad_reading"]
    flat=scan["exceptions"]["9-12"]
    if (set(scan["counts"])!=set(net.complete(WIDE)["frequencies"])
            or scan["excluded"]!=107 or set(scan["exceptions"])!={"9-12"}):
        raise ArithmeticError("rebuild the one-deletion calculation first")
    pairs=[]
    for row in flat["planar_carbon_tuples"]:
        p=dict(zip(flat["indices"],map(tuple,row),strict=True))
        pairs.append((p[6],p[9]))
    if len(pairs)!=8 or len(set(pairs))!=1:
        raise ArithmeticError("unexpected projection of exceptional planes")
    a,b=pairs[0]
    def positions(drift):
        cs=iso.nitrogen(drift)
        allowed=lat._measure(cs,6,N)
        x,y,z=a
        sign=1-2*(x%2)
        return [(x+sign*i,y+sign*j,z+sign*k) for i,j,k in lat._vectors(allowed)]
    def both(u):
        other=lat._measure(iso.nitrogen(u),9,N)
        return [q for q in positions(u) if lat._allowed(*lat._difference(q,b),other)]
    margin=Q(iso.OBS["additive_Hz"])
    states=positions(margin)
    if both(margin):
        raise ArithmeticError("plane not eliminated")
    bounds=[iso.squared_band(lat._difference(q,b)) for q in states]
    below=max(h for l,h in bounds if h<Q("3.24")**2)
    above=min(l for l,h in bounds if l>Q("3.24")**2)
    if any(l<=Q("3.24")**2<=h for l,h in bounds):
        raise ArithmeticError("gap is not empty")
    # Exact comparison at two endpoints, monotone between.
    last,first=Q(".741411780"),Q(".741411781")
    if both(last):
        raise ArithmeticError("bad drift endpoint")
    chart=dict(zip(flat["order"],flat["witness"],strict=True))
    cs=lat.constraints(net.DRIFT,net.complete(WIDE))
    del cs["9-12"]
    high=iso.nitrogen(first)
    cs.update({k:high[k] for k in ("6-28","9-28")})
    for n in both(first):
        points=[chart[i] for i in range(1,N)]+[list(n)]
        if list(vacancy(n)) in points or list(n) in points[:-1]:
            continue
        iso.check(points,cs)
        if not lat._planar([points[i-1] for i in flat["indices"]]):
            raise ArithmeticError("expected a plane")
        break
    else:
        raise ArithmeticError("no high-drift counterexample")
    return dict(pair_count=110,one_arbitrary_reading=True,
                carbon_exception="9-12",old_planes=len(pairs),
                carbon_positions=[list(a),list(b)],nitrogen_candidates=len(states),
                prediction_gap_Hz=[up(sqrt_ceiling(below,14),9),down(sqrt_lower(above,14),9)],
                matched_positions=0,drift_last_excluded_Hz=str(last),
                drift_first_admitted_Hz=str(first),high_drift_witness=points)


def reconstruct():
    iso.verified_labels()
    out={}
    base=None
    for name in iso.SCENARIOS:
        src=carbon_seeds(name=="wide") if name in ("wide","main") else base
        out[name],rows=solve(name,src)
        if name=="wide":
            base=rows
        result=out[name]
        print(name,result["survivors"],result["distinct"],len(result["fixed_scale_indices"]),
              result["nonflat_quartets"],flush=True)
    return dict(schema="qr-isotope-proof/1",sites=list(CORE),
        inputs={x:iso.file_digest(x) for x in ("diamond.json","isotope.json","embedding.json","frequencies.json")},
        controls=robust(),screens=[list(b) for b in (*net.SCREENS,net.ORDER)],cases=out)


def verify():
    if not same_json(reconstruct(),iso.proof()):
        raise ArithmeticError("different isotope proof")
    print("PASS nitrogen, spatial bounds and adversarial plane test",flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    if ap.parse_args().write:
        result=reconstruct()
        target=DATA/"isotope_proof.json"
        target.write_text(json.dumps(result,separators=(",",":"),allow_nan=False)+"\n")
        print("Reconstructed",target.name,target.stat().st_size,flush=True)
    else:
        verify()
