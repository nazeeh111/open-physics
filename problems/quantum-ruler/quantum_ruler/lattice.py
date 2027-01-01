"""Enumerate every allowed embedding of a measured diamond subgraph.

No coordinate fit is passed to the search. Coupling tests and geometry use
integer polynomials. All diagnostic distances are rounded down.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json

from .diamond import value_error, match, OBS
from .extent import sqrt_lower
from .geometry import DATA, down

CAL=json.loads((DATA/"frequencies.json").read_text())


def _measure(d, i, j):
    key=f"{min(i,j)}-{max(i,j)}"
    return d.get(key)


def constraints(additive,cal=CAL):
    if type(additive) is not Q or additive<0:
        raise ValueError("nonnegative rational drift bound required")
    a,b=map(Q,cal["coefficient_band_Hz"])
    r=Q(cal["relative_allowance"])
    m=Q(cal["error_multiple"])
    if not 0<a<=b or r<0 or m<0:
        raise ValueError("invalid coupling calibration")
    out={}
    for key,v in cal["frequencies"].items():
        center,spread=value_error(v)
        unit=Q(1,10**len(v.split("(")[0].partition(".")[2]))
        delta=additive+m*spread+r*abs(center)+unit*Q(cal.get("rounding_multiple",0))
        # L <= |S^2-D| / D^(5/2) <= H
        low=max(0,center-delta)/b
        high=(center+delta)/a
        if high<=0:
            raise ValueError("need positive frequencies")
        out[key]=(low.numerator**2,low.denominator**2,high.numerator**2,high.denominator**2)
    return out


def _allowed(x,y,z,bounds):
    d=x*x+y*y+z*z
    if not d:
        return False
    if bounds is None:
        return True
    a,b,c,e=bounds
    t=((x+y+z)**2-d)**2
    den=d**5
    return a*den<=b*t and e*t<=c*den


@lru_cache(maxsize=256)
def _vectors(bounds):
    a,b,_,_=bounds
    if a<=0:
        raise ValueError("no finite radius from this edge")
    r=0
    # |S^2-D| <= 2 D. Every coordinate therefore satisfies a*x^6 <= 4*b.
    while a*(r+1)**6<=4*b:
        r+=1
        if r>150:
            raise ValueError("unresolved, radius exceeds the enumerator budget")
    result=[]
    for x in range(-r,r+1):
        for y in range(-r+(x+r)%2,r+1,2):
            if a*(x*x+y*y)**3>4*b:
                continue
            start=-r+((3*(x%2)+r-x-y)%4)
            for z in range(start,r+1,4):
                if _allowed(x,y,z,bounds):
                    result.append((x,y,z))
    return tuple(result)


def _fits(v,prior):
    x,y,z=v
    for (u,w,p),bounds in prior:
        if not _allowed(x-u,y-w,z-p,bounds):
            return False
    return True


def _extensions(site,partial,cs):
    pairs=[(u,_measure(cs,site,k)) for k,u in partial.items()]
    anchor,limit=max(pairs,key=lambda t:Q(t[1][0],t[1][1]) if t[1] else Q(-1))
    if limit is None:
        raise ValueError("unresolved, no measured anchor")
    x,y,z=anchor
    sign=1-2*(x%2)
    prior=[(u,b) for u,b in pairs if u!=anchor]
    for j,k,l in _vectors(limit):
        if len(pairs)==1 and not j<=k<=l:
            continue
        pt=x+sign*j,y+sign*k,z+sign*l
        if _fits(pt,prior):
            yield pt


def placements(additive,cal=CAL):
    """Exact full search. The chosen order has a small, rigid first cluster."""
    cs=constraints(additive,cal)
    order=cal["order"]
    if len(order)!=len(set(order)) or not 2<=len(order)<=20:
        raise ValueError("need different ordered site numbers")
    origin=order[0]
    states=[{origin:(0,0,0)}]
    counts=[1]
    for j,site in enumerate(order[1:],1):
        # Cache the active leading cluster. Further sites need only be
        # checked against the suffix. This does not constrain any coordinate.
        cut=8 if j>=11 else j
        cache={}
        found=[]
        for p in states:
            key=tuple(p[k] for k in order[:cut])
            if key not in cache:
                cache[key]=list(_extensions(site,dict(zip(order[:cut],key,strict=True)),cs))
            tail=[(p[k],_measure(cs,site,k)) for k in order[cut:j]]
            for pt in cache[key]:
                if _fits(pt,tail):
                    found.append({**p,site:pt})
                    if len(found)>500000:
                        raise ArithmeticError("unresolved, search budget exceeded")
        counts.append(len(found))
        states=found
        if not states:
            break
    return counts,states


def _difference(a,b):
    return a[0]-b[0],a[1]-b[1],a[2]-b[2]


def _square(a):
    x,y,z=a
    return x*x+y*y+z*z


def _width(points):
    """Exact squared width and diameter in lattice units, points fixed."""
    edges=[_difference(a,b) for a,b in combinations(points,2)]
    diameter=max(map(_square,edges))
    smallest,den=diameter,1
    for (x,y,z),(u,v,w) in combinations(edges,2):
        a,b,c=y*w-z*v,z*u-x*w,x*v-y*u
        norm=a*a+b*b+c*c
        if norm==0:
            continue
        dots=[i*a+j*b+k*c for i,j,k in points]
        d2=(max(dots)-min(dots))**2
        if d2*den<smallest*norm:
            smallest,den=d2,norm
            if not d2:
                break
    if all((x*edges[0][1]==y*edges[0][0] and y*edges[0][2]==z*edges[0][1]
            and z*edges[0][0]==x*edges[0][2]) for x,y,z in edges):
        smallest=0
    return Q(smallest,den),diameter


def check_placement(points,additive,cal=CAL):
    """Read one placement in the first site's origin frame."""
    sites=cal["order"]
    if (not isinstance(points,list) or len(points)!=len(sites)
            or any(type(p) not in (list,tuple) or len(p)!=3 or any(type(x) is not int for x in p)
                   for p in points)):
        raise ValueError("expected one lattice triple per site")
    cs=constraints(additive,cal)
    for (x,y,z) in points:
        if x%2!=y%2 or x%2!=z%2 or (x+y+z)%4!=3*(x%2):
            raise ValueError("off-lattice point")
    for (i,p),(j,t) in combinations(zip(sites,points,strict=True),2):
        if not _allowed(*_difference(p,t),_measure(cs,i,j)):
            raise ValueError("placement violates a distance or coupling")
    return True


def evaluate(additive,cal=CAL):
    counts,states=placements(additive,cal)
    if not states:
        return dict(status="inconsistent",additive_Hz=str(additive),counts=counts)
    mapping=match(OBS['imaging'])
    target=[m for m in OBS["ghz_overlap"] if len(m["sites"])==7][0]
    labels=sorted(s for s in target["sites"] if s in mapping)
    selected=[mapping[s]["site"] for s in labels]
    step=Q(cal["minimum_step_nm"])
    if step<=0 or not set(selected)<=set(cal["order"]):
        raise ValueError("incomplete spatial identification")
    signatures={tuple(row[s] for s in selected):row for row in states}
    width=diam=None
    planar=0
    for sig,row in signatures.items():
        w,d=_width(sig)
        if width is None or w<width:
            width=w
            minimum=row
        if diam is None or d<diam:
            diam=d
            far=row
        planar+=int(w==0)
    def ordered(solution):
        witness=[list(solution[k]) for k in cal["order"]]
        check_placement(witness,additive,cal)
        return witness
    return dict(status="coplanarity excluded" if width else "planar placement admitted",
                additive_Hz=str(additive),counts=counts,selected_register=labels,cluster_sites=selected,
                signatures=len(signatures),coplanar_signatures=planar,minimum_width_squared_steps=str(width),
                minimum_diameter_squared_steps=str(diam),witness_width=ordered(minimum),witness_diameter=ordered(far),
                width_nm_lower=down(sqrt_lower(width*step*step),8),
                diameter_nm_lower=down(sqrt_lower(Q(diam)*step*step),8))


def with_extra(cal,branches):
    """Add only readings involving specified auxiliary spins."""
    order=cal['order']+[i for block in branches for i in block]
    freq=dict(cal['frequencies'])
    for edge,value in cal['auxiliary']['frequencies'].items():
        if all(int(t) in order for t in edge.split('-')):
            freq[edge]=value
    return {**cal,'order':order,'frequencies':freq}


def extend(p,remaining,cs):
    """Return the first admissible extension, or exhaust the possible vectors."""
    if not remaining:
        return p
    site=remaining[0]
    for pt in _extensions(site,p,cs):
        result=extend({**p,site:pt},remaining[1:],cs)
        if result is not None:
            return result
    return None


def approach(cal,drift,solutions,branches):
    """Prove each extremum by exhausting all base rows below a joint witness.

    Disjoint auxiliary tests are used only for pruning. The reported witness
    must satisfy the full joint test including collisions across branches.
    """
    complete=with_extra(cal,branches)
    cs=constraints(drift,complete)
    cache={}
    neighbors={}
    for group in branches:
        neighbors[tuple(group)]=[i for i in cal['order'] if any(_measure(cs,i,j) for j in group)]

    def allowed(p,group):
        sites=neighbors[tuple(group)]
        key=tuple(group),tuple(p[i] for i in sites)
        if key not in cache:
            sub={i:p[i] for i in sites}
            cache[key]=extend(sub,group,cs) is not None
        return cache[key]

    out=dict(count_readings=len(complete["frequencies"]),order=complete["order"])
    for name,idx in (("width",0),("diameter",1)):
        conflicts=[0]*(len(branches)+1)
        for row in sorted(solutions,key=lambda r:r[idx]):
            p=row[2]
            for k,group in enumerate(branches):
                if not allowed(p,group):
                    conflicts[k]+=1
                    break
            else:
                q=extend(p,complete["order"][len(p):],cs)
                if q is None:
                    conflicts[-1]+=1
                    continue
                witness=[list(q[i]) for i in complete["order"]]
                check_placement(witness,drift,complete)
                out[name]=dict(minimum_squared_steps=str(row[idx]),
                               lower_nm=down(sqrt_lower(Q(row[idx])*Q(cal['minimum_step_nm'])**2),8),
                               rejected_by_block=conflicts,witness=witness)
                break
        else:
            raise ValueError("no compatible extension for the supplied readings")
    return out


def selection():
    members=next(row["sites"] for row in OBS["ghz_overlap"] if len(row["sites"])==7)
    mapping=match(OBS["imaging"])
    return [mapping[s]["site"] for s in sorted(members) if s in mapping]


def _planar(points):
    """Rank at most two, using integer triple products."""
    p,q,*rest=points
    x,y,z=_difference(q,p)
    for other in rest:
        u,v,w=_difference(other,p)
        a,b,c=y*w-z*v,z*u-x*w,x*v-y*u
        if a or b or c:
            return all(a*(i-p[0])+b*(j-p[1])+c*(k-p[2])==0 for i,j,k in rest)
    return True


def _base_planes(states,indices):
    return [p for p in states if _planar([p[i] for i in indices])]


def _neighbors(plane,delta,sites,cal):
    """Count placements of spin 13 for a selected set of its four readings."""
    extra=with_extra(cal,[[13]])
    cs=constraints(delta,extra)
    for k in list(cs):
        i,j=map(int,k.split("-"))
        if 13 in (i,j) and (j if i==13 else i) not in sites:
            del cs[k]
    return list(_extensions(13,plane,cs))


def drift_test(cal=CAL):
    """Bracket the first error allowance admitting a plane for the base readings plus spin 13."""
    lo=Q(".5895567570")
    hi=Q(".5895567571")
    # One superset suffices for both sides, by monotonicity of admissible sets.
    counts,states=placements(Q(".60"),cal)
    indices=selection()
    planes=_base_planes(states,indices)
    full=with_extra(cal,[[13]])
    tests=[]
    for limit in (lo,hi):
        witness=None
        for p in planes:
            try:
                check_placement([p[i] for i in cal["order"]],limit,cal)
            except ValueError:
                continue
            found=extend(p,[13],constraints(limit,full))
            if found:
                witness=[list(found[i]) for i in full["order"]]
                check_placement(witness,limit,full)
                break
        tests.append(witness)
    if tests[0] is not None or tests[1] is None:
        raise ArithmeticError("drift threshold changed")
    return dict(plane_test_readings=len(full['frequencies']),outer_Hz="0.60",
                counts=counts,outer_base_planes=len(planes),last_excluded_Hz=str(lo),
                admitted_Hz=str(hi),order=full["order"],admitted_placement=tests[1])


def omission(cal=CAL):
    """One admissible plane when cluster site 19 and all its readings are dropped."""
    whole=with_extra(cal,cal["auxiliary"]["branches"])
    sub={**whole,"order":[i for i in whole["order"] if i!=19],
         "frequencies":{k:v for k,v in whole["frequencies"].items() if '19' not in k.split('-')},
         "coefficient_band_Hz":["5355","5355"]}
    pts=[[0,0,0],[-2,0,2],[-3,3,-1],[-1,3,-3],[0,2,-6],[-8,-2,-2],[1,9,-3],
         [5,7,-1],[2,4,-14],[6,10,-16],[-8,-12,-16],[0,12,-12],[0,-6,-22],
         [-5,-9,-27],[1,-11,-15],[-14,-6,-8]]
    check_placement(pts,Q(".55"),sub)
    points=dict(zip(sub["order"],pts,strict=True))
    for index in selection():
        if index==19:
            continue
        x,y,z=points[index]
        if 11*x-7*y+z!=-20:
            raise ArithmeticError("missing-site plane failed")
    return dict(spin_removed=19,count_readings=len(sub["frequencies"]),order=sub["order"],
                witness=pts,coefficient_Hz=5355,plane="11x-7y+z=-20")


def rounding_test(cal=CAL,omitted=None):
    """Charge 1.5 of the last printed unit on top of existing allowances."""
    from .network import additional
    loose={**cal,"rounding_multiple":"1.5"}
    d=Q(".55")
    counts,states=placements(d,loose)
    sites=selection()
    rows=[(*_width([p[i] for i in sites]),p) for p in states]
    return dict(counts=counts,planes=sum(w==0 for w,_,_ in rows),
                extended=approach(loose,d,rows,loose["auxiliary"]["branches"]),
                network=additional(loose,rows,omitted))


def reconstruct(cal=CAL):
    """Rebuild all three stages including adversarial and nonempty placements."""
    d=Q("0.55")
    counts,states=placements(d,cal)
    sites=selection()
    rows=[(*_width([p[i] for i in sites]),p) for p in states]
    flats=[entry[2] for entry in rows if entry[0]==0]
    if len(flats)!=1 or _base_planes(states,sites)!=flats:
        raise ArithmeticError("unexpected number of flat configurations")
    flat=flats[0]
    alt=[list(flat[k]) for k in cal["order"]]
    check_placement(alt,d,cal)
    probe=[8,9,12,19]
    counts13={}
    for length in range(1,len(probe)+1):
        for subset in combinations(probe,length):
            counts13["-".join(map(str,subset))]=len(_neighbors(flat,d,subset,cal))
    first=approach(cal,d,rows,[[13]])
    all_edges=approach(cal,d,rows,cal["auxiliary"]["branches"])
    for cases,blocks in [(first,[[13]]),(all_edges,cal["auxiliary"]["branches"])]:
        common={**with_extra(cal,blocks),"coefficient_band_Hz":["5355","5355"]}
        for k in ("width","diameter"):
            check_placement(cases[k]["witness"],d,common)
    from .network import additional
    omitted=omission(cal)
    network=additional(cal,rows,omitted)
    del rows,states
    return dict(schema="qr-diamond/1",additive_Hz=str(d),
                active_cluster_indices=sites,order=cal['order'],counts=counts,
                readings=len(cal['frequencies']),coplanar_count=len(flats),
                coplanar_placement=alt,extensions_of_plane_at_13=counts13,
                after_13=first,after_all=all_edges,
                threshold=drift_test(cal),omission=omitted,network=network,
                extra_rounding=rounding_test(cal,omitted))
