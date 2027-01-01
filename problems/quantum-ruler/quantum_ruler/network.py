"""Cross-checks for the 27-carbon resonance network.

The integer search uses the 108 carbon pairs with numeric fits in both
electron projections. No fitted coordinates are inputs. The order of sites
and the screening tests change running time only.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations

from . import lattice as lat
from .extent import sqrt_lower
from .geometry import down

DRIFT = Q(".55")
ORDER = (10,11,14,17,27,15,16,20,13,22,23,21,26,24,25)
SCREENS = ((13,22,23),(21,),(10,11,20),(14,17,27),(26,),(24,),(25,),ORDER[:8])
REPAIR = ((13,),(21,),(10,11),(14,17,27))


def _without(freq,site):
    return {edge:v for edge,v in freq.items() if site not in map(int,edge.split("-"))}


def reduced(cal):
    """Remove imaging label 19 from both the measured graph and the target."""
    extra={**cal["auxiliary"]["frequencies"],**{k:cal["remaining"][k] for k in cal["rescue"]}}
    return {**cal,"order":[i for i in cal["order"] if i!=19],
            "frequencies":_without(cal["frequencies"],19),
            "auxiliary":{"frequencies":_without(extra,19),"branches":REPAIR}}


def complete(cal):
    """Add remaining numerical two-projection frequencies, skipping no vertex in use."""
    freq=dict(cal["frequencies"])
    order=cal["order"]+list(ORDER)
    for src in (cal["auxiliary"]["frequencies"],cal["remaining"]):
        for k,v in src.items():
            i,j=map(int,k.split("-"))
            if {i,j}<=set(order):
                if k in freq and freq[k]!=v:
                    raise ValueError("conflicting readings")
                freq[k]=v
    if (len(order)!=len(set(order)) or set(order)!=(set(range(1,28)) if 19 in order else set(range(1,28))-{19})
            or len(freq)!=(108 if 19 in order else 99)):
        raise ValueError("unexpected carbon graph")
    return {**cal,"order":order,"frequencies":freq}


def _solver(cal):
    """Exact extension with a cache indexed only by measured neighbors.

    Each cached set is allowed to contain collisions with unconnected spins.
    Those collisions are always checked against the entire current assignment
    on use. No second symmetry reduction is made after placing the core.
    """
    return extension_solver(cal["order"],lat.constraints(DRIFT,cal))


def extension_solver(order,cs):
    """General fixed-bound solver. The initial partial assignment is prechecked."""
    neighbors={i:tuple(j for j in sorted(order) if lat._measure(cs,i,j))
               for i in order}

    @lru_cache(maxsize=20000)
    def options(site,boundary):
        if not boundary:
            raise ValueError("missing finite-radius anchor")
        prior=[(t,lat._measure(cs,site,j)) for j,t in boundary]
        anchor,limit=max(prior,key=lambda z:Q(z[1][0],z[1][1]))
        rest=[(p,b) for p,b in prior if p!=anchor]
        x,y,z=anchor
        sign=1-2*(x%2)
        results=[]
        for u,v,w in lat._vectors(limit):
            point=x+sign*u,y+sign*v,z+sign*w
            if lat._fits(point,rest):
                results.append(point)
        return tuple(results)

    def search(part,order):
        if not order:
            return part
        i=order[0]
        frontier=tuple((j,part[j]) for j in neighbors[i] if j in part)
        for pt in options(i,frontier):
            if pt in part.values():
                continue
            ans=search({**part,i:pt},order[1:])
            if ans is not None:
                return ans
        return None

    return search


def all_readings(cal,rows):
    """Minimize two geometric observables over full joint placements."""
    model=complete(cal)
    fixed={**model,"coefficient_band_Hz":["5355","5355"]}
    search=_solver(model)
    failed={}

    def try_joint(core):
        key=tuple(core[k] for k in cal["order"])
        if key in failed:
            return failed[key]
        for i,group in enumerate(SCREENS):
            if search(core,group) is None:
                failed[key]=i
                return i
        placed=search(core,ORDER)
        if placed is None:
            failed[key]=len(SCREENS)
            return len(SCREENS)
        return [list(placed[i]) for i in model["order"]]

    result=dict(order=model["order"], count_readings=len(model["frequencies"]),
                screens=[list(g) for g in SCREENS])
    for idx,name in enumerate(("width","diameter")):
        rejected=[0]*(len(SCREENS)+1)
        for by_width,by_distance,p in sorted(rows,key=lambda item:item[idx]):
            target=(by_width,by_distance)[idx]
            witness=try_joint(p)
            if type(witness)==int:
                rejected[witness]+=1
                continue
            lat.check_placement(witness,DRIFT,model)
            try:
                lat.check_placement(witness,DRIFT,fixed)
                common=True
            except ValueError:
                common=False
            nm2=Q(target)*Q(cal["minimum_step_nm"])**2
            result[name]=dict(minimum_squared_steps=str(target),lower_nm=down(sqrt_lower(nm2),8),
                              rejected_by_block=rejected,witness=witness,
                              this_witness_allows_5355=common)
            break
        else:
            raise ValueError("inconsistent full measurement set")
    return result


def _proper_subsets(repair,flat):
    """A common-scale planar completion for each single deletion from the bridge."""
    order=repair["order"]
    out={}
    for key in repair["rescue"]:
        freq={k:v for k,v in repair["frequencies"].items() if k!=key}
        model={**repair,"frequencies":freq,"coefficient_band_Hz":["5355","5355"]}
        cs=lat.constraints(DRIFT,model)
        # Once the 5-10 reading is dropped, the 11-12 reading anchors the pair.
        extension=[11,10] if key=="5-10" else [10,11]
        p=lat.extend(flat,extension,cs)
        if p is None:
            raise ArithmeticError("missing proper-subset witness")
        witness=[list(p[i]) for i in order]
        lat.check_placement(witness,DRIFT,model)
        out[key]=witness
    return out


def without_19(cal,omission):
    """Two extensions of the 64-reading flat alternative after dropping site 19."""
    b=reduced(cal)
    counts,states=lat.placements(DRIFT,b)
    indices=[i for i in lat.selection() if i!=19]
    rows=[(*lat._width([p[i] for i in indices]),p) for p in states]
    repaired=lat.approach(b,DRIFT,rows,REPAIR)
    if not cal.get("rounding_multiple",0):
        p={k:tuple(x) for k,x in zip(omission["order"],omission["witness"],strict=True)}
        if not lat._planar([p[i] for i in indices]):
            raise ArithmeticError("bad starting plane")
        repaired["proper_subsets_fixed_5355"]=_proper_subsets(lat.with_extra(b,REPAIR),p)
    return dict(order=b["order"],indices=indices,counts=counts,
                base_planes=sum(w==0 for w,_,_ in rows),after_four=repaired,
                all_readings=all_readings(b,rows))


def _flat_bases(model):
    """Enumerate exactly the four-carbon coplanar placements after one deletion.

    For the first eight fixed positions, the three remaining variables each
    have a finite domain even after any one measurement is dropped. Intersect
    with their three mutual constraints and an integer determinant condition.
    """
    anchors=model["order"][:8]
    _,seeds=lat.placements(DRIFT,{**model,"order":anchors})
    cs=lat.constraints(DRIFT,model)
    flat=[]
    for seed in seeds:
        leaves={k:list(lat._extensions(k,seed,cs)) for k in [9,12,18]}
        for p in leaves[9]:
            pair=lat._measure(cs,9,18)
            tail=[r for r in leaves[18] if lat._allowed(*lat._difference(p,r),pair)]
            x,y,z=lat._difference(p,seed[6])
            for q in leaves[12]:
                if not lat._allowed(*lat._difference(p,q),lat._measure(cs,9,12)):
                    continue
                u,v,w=lat._difference(q,seed[6])
                a,b,c=y*w-z*v,z*u-x*w,x*v-y*u
                m=sum(j*k for j,k in zip((a,b,c),seed[6]))
                for r in tail:
                    if a*r[0]+b*r[1]+c*r[2]!=m:
                        continue
                    if lat._allowed(*lat._difference(q,r),lat._measure(cs,12,18)):
                        flat.append({**seed,9:p,12:q,18:r})
    return len(seeds),flat


def _survives(p,cs):
    """Only a completely searched group may justify a rejection."""
    for group in ((13,),(21,),(10,11),(14,17,27),(26,),(13,22,23)):
        prev=set(p)
        for k in group:
            if not any(lat._measure(cs,j,k) and lat._measure(cs,j,k)[0] for j in prev):
                # Without a finite search radius skip this screen entirely.
                break
            prev.add(k)
        else:
            if lat.extend(p,group,cs) is None:
                return False
    return True


def _diagnostic(model,partial):
    """Determine what every surviving plane predicts for a missing 9-12 reading."""
    if not partial:
        raise ValueError("no exceptional planes")
    # All screened candidates must imply the same dipolar magnitude.
    invariants=set()
    for p in partial:
        diff=lat._difference(p[9],p[12])
        invariants.add((lat._square(diff),sum(diff)**2))
    if len(invariants)!=1:
        raise ArithmeticError("different plane predictions")
    r,s=invariants.pop()
    small,large=map(Q,model["coefficient_band_Hz"])
    lo=small**2*(s-r)**2/r**5
    hi=large**2*(s-r)**2/r**5
    # Display a containing interval. Check both directions by squaring.
    interval=["0.81977127","0.82437674"]
    if not 0<Q(interval[0])**2<=lo<=hi<=Q(interval[1])**2:
        raise ArithmeticError("rounding of held-out band")
    search=_solver(model)
    fixed={**model,"coefficient_band_Hz":["5355","5355"]}
    common=_solver(fixed)
    cores=[]
    witness=None
    for p in partial:
        placed=search(p,ORDER)
        if placed is None:
            continue
        lat.check_placement([placed[k] for k in model["order"]],DRIFT,model)
        # A completion at the same coefficient everywhere is stronger.
        specific=common(p,ORDER)
        if specific is None:
            raise ArithmeticError("common-scale completion absent")
        pts=[list(specific[k]) for k in model["order"]]
        lat.check_placement(pts,DRIFT,fixed)
        carbons=[list(p[i]) for i in lat.selection()]
        if not lat._planar(carbons) or any(x-y!=-2 for x,y,z in carbons):
            raise ArithmeticError("exceptional plane changed")
        cores.append(carbons)
        if witness is None:
            witness=pts
    if witness is None:
        raise ArithmeticError("no joint completion for exceptional planes")
    return dict(omitted="9-12",order=model["order"],screened=len(partial),
                planar_carbon_tuples=cores,indices=lat.selection(),plane="x-y=-2",
                coefficient_Hz=5355,witness=witness,steps_squared=r,
                axial_sum_squared=s,prediction_Hz=interval)


def deletion_scan(cal):
    """Prove or falsify coplanarity after dropping each of the 108 edges."""
    model=complete(cal)
    primary=set(model["order"][:8])|{9,12,18}
    base_edges=[edge for edge in model["frequencies"] if set(map(int,edge.split("-")))<=primary]
    if len(base_edges)!=44:
        raise ArithmeticError("unexpected primary graph")
    common=_flat_bases(model)
    rows={}
    diagnostics={}
    for drop in sorted(model["frequencies"],key=lambda k:tuple(map(int,k.split('-')))):
        order=model["order"]
        if drop in ("1-4","2-4"):
            order=[1,2,3,4]+order[4:]
        elif drop=="1-2":
            order=[1,4,3,2]+order[4:]
        trial={**model,"order":order,
               "frequencies":{k:v for k,v in model["frequencies"].items() if k!=drop}}
        cs=lat.constraints(DRIFT,trial)
        count,flat=_flat_bases(trial) if drop in base_edges else common
        survivors=[]
        four=[p for p in flat if _survives(p,cs)]
        if drop=="9-19" and four:
            raise ArithmeticError("no finite-radius anchor for label 19")
        for p in four:
            for q in lat._extensions(19,p,cs):
                joined={**p,19:q}
                if lat._planar([joined[k] for k in (6,9,12,18,19)]) and _survives(joined,cs):
                    survivors.append(joined)
        if survivors:
            if drop!="9-12":
                raise ArithmeticError("new possible exception requires full joint test")
            diagnostics[drop]=_diagnostic(trial,survivors)
        rows[drop]=[count,len(flat),len(four),len(survivors)]
    return dict(order_of_counts=["rigid_seeds","flat_four","screened_four","screened_five"],
                counts=rows,excluded=len(rows)-len(diagnostics),exceptions=diagnostics)


def additional(cal,rows,omitted):
    """Use the same core placements as the main calculation."""
    return dict(all_readings=all_readings(cal,rows),without_19=without_19(cal,omitted),
                one_bad_reading=deletion_scan(cal))


def frequency_band_squared(order,points,limits):
    """Allowed ideal dipolar magnitude squared, in Hz², for imaging pair 9-12."""
    p=dict(zip(order,points,strict=True))
    u=lat._difference(p[9],p[12])
    r=lat._square(u)
    return tuple(Q(a)**2*(sum(u)**2-r)**2/r**5 for a in limits)


def remeasure(low,high=None):
    """Test a new bound on the 9-12 ideal coupling against one arbitrary bad reading.

    This uses the shipped exhaustive geometry proof, as other atlas tests use
    checked numerical constants. Every positive decision also requires an
    explicit compatible nonplanar configuration. A failure to find such a
    configuration among the short list leaves feasibility unverified.
    """
    import json
    if type(low) is not Q or low<0 or (high is not None and (type(high) is not Q or high<low)):
        raise ValueError("expected a nonnegative lower limit and an optional ordered upper limit")
    proof=json.loads((lat.DATA/"embedding.json").read_text())
    wide=proof["extra_rounding"]["network"]
    scan=wide["one_bad_reading"]
    cal=complete({**lat.CAL,"rounding_multiple":"1.5"})
    if (set(scan["counts"])!=set(cal["frequencies"]) or scan["excluded"]!=107
            or set(scan["exceptions"])!={"9-12"}):
        raise ValueError("unknown deletion evidence")
    omit=dict(cal,frequencies={k:v for k,v in cal["frequencies"].items() if k!="9-12"})
    exceptional=scan["exceptions"]["9-12"]
    limits=cal["coefficient_band_Hz"]
    sq=frequency_band_squared(exceptional["order"],exceptional["witness"],limits)
    def fits(order,witness):
        a,b=frequency_band_squared(order,witness,limits)
        lat.check_placement(witness,DRIFT,{**omit,"order":order})
        return low**2<=b and (high is None or high**2>=a)
    result=dict(kind="repeat-measurement sensitivity",target="coplanar five carbons",
                pair="9-12",lower_Hz=str(low),upper_Hz=str(high) if high is not None else None,
                planar_squared_Hz2=list(map(str,sq)),plane_band_Hz=exceptional["prediction_Hz"],
                assumptions="one arbitrary bad original reading, wider rounding on the rest, true dipole interval on repeat",
                support="quantum_ruler/data/embedding.json")
    if fits(exceptional["order"],exceptional["witness"]):
        return dict(result,status="admitted",witness="extra_rounding.network.one_bad_reading.exceptions.9-12")
    for prefix,section in [("",proof),("extra_rounding.",proof["extra_rounding"])]:
        opt=section["network"]["all_readings"]
        for name in ("width","diameter"):
            if fits(opt["order"],opt[name]["witness"]):
                return dict(result,status="excluded",witness=prefix+"network.all_readings."+name)
    return dict(result,status="feasibility unverified",witness=None,
                caution="Repeat excludes the flat band but a joint nonflat example was not verified. Check calibration.")
