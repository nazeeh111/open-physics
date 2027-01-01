"""Reconstruct the predictions for missing nitrogen-carbon data.

The first reduction uses no nitrogen frequencies. Admitting a carbon
placement with *some* extension is a necessary filter only. All positions
outside the initial twelve-site set are freed before each joint search.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
import json

from quantum_ruler import lattice as lat, network as net, isotope as iso
from quantum_ruler.isotope import CORE, N, WIDE
from quantum_ruler.geometry import DATA, down, up
from quantum_ruler.extent import sqrt_lower, sqrt_ceiling
from quantum_ruler.spectra import same_json
from tools.isotopes import carbon_seeds, vacancy


def carbon_filter(base):
    cs=lat.constraints(net.DRIFT,net.complete(WIDE))
    search=net.extension_solver(range(1,N),cs)
    counts=[len(base)]
    for block in (*net.SCREENS,net.ORDER):
        base=[p for p in base if search(p,block) is not None]
        counts.append(len(base))
    return base,counts


def run(base,hidden):
    # Projection is lossless for a prediction only if both endpoints are
    # retained or their coordinates are fixed by the carbon search.
    if any(i not in CORE and len({p.get(i) for p in base if i in p})!=1 for i in hidden):
        raise ArithmeticError("withheld endpoint varies outside the projected tuple")
    cs=iso.constraints("wide")
    for site in hidden:
        del cs[f"{site}-{N}"]
    search=net.extension_solver(range(1,N+1),cs)
    early=sorted(i for i in base[0] if lat._measure(cs,i,N))
    if len(early)<2:
        raise ArithmeticError("avoid a second symmetry reduction")
    paths={}
    bands={}
    examples={}
    for p in base:
        key=tuple(p[i] for i in early)
        if key not in paths:
            paths[key]=list(lat._extensions(N,dict(zip(early,key,strict=True)),cs))
        for n in paths[key]:
            v=vacancy(n)
            if n in p.values() or v in p.values():
                continue
            part={**p,N:n,N+1:v}
            sites=tuple(part[i] for i in CORE)
            if sites in bands or search(part,(13,22,23)) is None:
                continue
            full=search(part,net.ORDER)
            if full is None:
                continue
            signal=tuple(iso.squared_band(lat._difference(full[i],n)) for i in hidden)
            bands[sites]=signal
            if signal not in examples:
                points=[list(full[i]) for i in range(1,N+1)]
                iso.check(points,cs)
                examples[signal]=points
    counts=Counter(bands.values())
    results=[]
    for sig in sorted(counts):
        desc=[]
        for i,(lo,hi) in zip(hidden,sig,strict=True):
            desc.append(dict(carbon=i,low_squared=str(lo),high_squared=str(hi),
                         outer_Hz=[down(sqrt_lower(lo,14),9),up(sqrt_ceiling(hi,14),9)]))
        results.append(dict(bands=desc,distinct=counts[sig],example=examples[sig]))
    print("withheld",hidden,len(bands),len(results),flush=True)
    return dict(withheld=list(hidden),pairs=len(cs),distinct=len(bands),predictions=results)


def pair_design(base,chosen):
    """Keep only two of the five dual-projection nitrogen contacts.

    For a pair involving marker 13 the nitrogen is placed from one
    measured anchor. A second, already placed carbon prevents a repeated
    symmetry quotient. Marker 13 is then searched with all the other markers.
    """
    cs=iso.constraints("wide")
    for i in (1,2,6,9,13):
        if i not in chosen:
            del cs[f"{i}-{N}"]
    search=net.extension_solver(range(1,N+1),cs)
    early=sorted(set(chosen)-{13})
    if len(early)==1:
        early.append(1 if early[0]!=1 else 2)
    paths={}
    results={}
    for p in base:
        key=tuple(p[i] for i in early)
        if key not in paths:
            paths[key]=list(lat._extensions(N,dict(zip(early,key,strict=True)),cs))
        for n in paths[key]:
            v=vacancy(n)
            if n in p.values() or v in p.values():
                continue
            part={**p,N:n,N+1:v}
            sites=tuple(part[i] for i in CORE)
            if sites in results:
                continue
            flat=iso.tetra(sites[:4])[0]==0
            # A single verified counterexample suffices to reject a design.
            if not flat and chosen!=(6,9):
                continue
            if search(part,(13,22,23)) is None:
                continue
            full=search(part,net.ORDER)
            if full is None:
                continue
            points=[list(full[i]) for i in range(1,N+1)]
            if flat:
                iso.check(points,cs)
                return dict(contacts=list(chosen),flat_admitted=True,example=points)
            results[sites]=points
    if not results:
        raise ArithmeticError(f"design {chosen} needs a full nonplanar search")
    info=iso.shape(list(results),range(4))["width"]
    points=list(results.values())[info["example"]]
    iso.check(points,cs)
    return dict(contacts=list(chosen),flat_admitted=False,distinct=len(results),
                minimum_width_squared_steps=info["squared_steps"],width_lower_nm=info["lower_nm"],example=points)


def calibration(doc):
    """Sharp lower limit on the nitrogen-specific additive allowance."""
    rows=doc["cases"]["wide"]["witnesses"]
    implied={iso.squared_band(lat._difference(r[8],r[-1])) for r in rows}
    if len(implied)!=1:
        raise ArithmeticError("check the inferred coupling")
    last,first=Q(".2532550738"),Q(".2532550739")
    if first>Q(iso.OBS["additive_Hz"]):
        raise ArithmeticError("need subset of original search")
    cs=iso.nitrogen(last)
    if any(lat._allowed(*lat._difference(p[8],p[-1]),cs["9-28"]) for p in rows):
        raise ArithmeticError("a narrower nitrogen allowance must be excluded")
    edges=lat.constraints(net.DRIFT,net.complete(WIDE))
    edges.update(iso.nitrogen(first))
    fixed={**net.complete(WIDE),"coefficient_band_Hz":["5355","5355"]}
    common=lat.constraints(net.DRIFT,fixed)
    common.update(iso.nitrogen(first,coefficients=["1525","1525"]))
    for index in doc["cases"]["wide"]["fixed_scale_indices"]:
        try:
            iso.check(rows[index],common)
            iso.check(rows[index],edges)
        except ValueError:
            continue
        break
    else:
        raise ArithmeticError("no witness for sharp threshold")
    return dict(target="9-28",inconsistent_through_Hz=str(last),compatible_at_Hz=str(first),
                wide_witness_index=index,carbon_coefficient_Hz=5355,nitrogen_coefficient_Hz=1525)


def reconstruct():
    base,counts=carbon_filter(carbon_seeds(True))
    print("carbon-only filter",counts,flush=True)
    doc=iso.proof()
    rows={i:run(base,(i,)) for i in (1,2,6,9)}
    for i,row in rows.items():
        prior=iso._old_band(i)
        survivors=[]
        for r in row["predictions"]:
            b=r["bands"][0]
            if Q(b["low_squared"])<=prior[1] and Q(b["high_squared"])>=prior[0]:
                survivors.append(r)
        if len(survivors)!=1 or survivors[0]["distinct"]!=doc["cases"]["wide"]["distinct"]:
            raise ArithmeticError("withheld edge did not recover the observed branch")
    controls=run(base,(1,2))
    designs=[]
    for pair in combinations((1,2,6,9,13),2):
        record=pair_design(base,pair)
        print("flat allowed",pair,record["flat_admitted"],record.get("width_lower_nm"),flush=True)
        designs.append(record)
    return dict(schema="qr-withhold/1",proof_sha256=iso.file_digest("isotope_proof.json"),
                paired_control=controls,two_contact_designs=designs,
                carbon_survivors=counts,calibration=calibration(doc),cases={str(k):v for k,v in rows.items()})


def verify():
    if not same_json(reconstruct(),json.loads((DATA/"withheld.json").read_text())):
        raise ArithmeticError("withheld measurement prediction changed")
    print("PASS withheld nitrogen measurements and allowance at first compatible geometry",flush=True)


if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    if p.parse_args().write:
        obj=reconstruct()
        path=DATA/"withheld.json"
        path.write_text(json.dumps(obj,separators=(",",":"),allow_nan=False)+"\n")
        print("Wrote",path.name,path.stat().st_size)
    else:
        verify()
