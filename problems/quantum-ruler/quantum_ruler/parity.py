"""Relative parity or translated-grid tests, allowing coherent leakage."""
from fractions import Fraction as Q
from hashlib import sha256
import json

from . import linear
from .spectra import _MISSING, require_report, same_json
from .spectra import (_keys, _names, bounds, number, thermal_floor,
                      coherence, response_rows)


def _compile(data):
    comb = data.get("schema")=="qr-comb/1"
    fields = ("coordinate","period") if comb else ()
    _keys(data, fields+("schema","kind","source","state","channel_units","min_abs_E_meV",
                 "temperature_upper_K","even_tail_ratio_cap","observations"),
          ("coherence_cap","coherence_justification","even_total_upper"))
    if (data["schema"] not in ("qr-parity/1","qr-comb/1") or data["state"]!="spin-gibbs" or
            data["channel_units"]!="common-symmetrized" or
            data["kind"] not in ("measurement","fit","simulation","design") or
            not isinstance(data['source'],str) or not data['source'].strip()):
        raise ValueError("expected calibrated relative parity observations under spin-gibbs")
    if comb and (not isinstance(data["coordinate"],str) or not data["coordinate"].strip()
                 or type(data["period"])!=int or data["period"]<1):
        raise ValueError("use an integer coordinate description and a positive integer period")
    observations = data["observations"]
    _names(observations)
    gamma = coherence(data)
    f = thermal_floor(number(data['min_abs_E_meV']),number(data['temperature_upper_K']))
    rows, caps, labels = [], [], []
    for ob in observations:
        _keys(ob,("id","bounds","response"))
        _keys(ob['response'],("odd","even"))
        interval = ob['bounds']
        if not isinstance(interval,list) or len(interval)!=2 or interval==[None,None]:
            raise ValueError("supply at least one bound on each observation")
        lo,hi = [None if z is None else number(z) for z in interval]
        if hi is not None and lo is not None and hi<lo:
            raise ValueError("reversed interval")
        lower,upper = zip(*(bounds(ob['response'][k]) for k in ('odd','even')))
        if min(lower)<0:
            raise ValueError("use nonnegative mixing bounds")
        for small,large,suffix in response_rows(lower,upper,(True,False),gamma):
            if hi is not None:
                rows.append(list(small))
                caps.append(hi)
                labels.append(ob['id']+suffix+':upper')
            if lo is not None:
                rows.append([-v for v in large])
                caps.append(-lo)
                labels.append(ob['id']+suffix+':lower')
    tail = data['even_tail_ratio_cap']
    if tail is not None and number(tail) < 0:
        raise ValueError("nonnegative tail ratio required")
    if "even_total_upper" in data:
        # Use a fixed subtraction if the evidence bounds a total. Replacing
        # it by a multiple of v can give false positives in coherent fits.
        total = number(data["even_total_upper"])
        if tail is not None or total < 0:
            raise ValueError("a fixed even total requires a nonnegative upper bound and a null ratio cap")
        rows.append([Q(0),Q(1)])
        caps.append(total)
        labels.append("even-total:upper")
        objective = [f,Q(0)]
    else:
        objective = [f,-1-number(tail)] if tail is not None else [Q(0),Q(0)]
    return rows,caps,objective,f,labels


def parity_report(data, supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    rows,caps,objective,f,labels = _compile(data)
    tail = data['even_tail_ratio_cap']
    total = number(data['even_total_upper']) if 'even_total_upper' in data else None
    adverse = supplied is not _MISSING and supplied.get('test')=='adverse completion'
    if supplied is _MISSING:
        try:
            cert = linear.solve(rows,caps,objective)
        except linear.Unbounded:
            # There must be a feasible nonpositive contrast. Exhibit one.
            adverse = True
    else:
        cert = supplied['certificate']
    if adverse:
        if total is not None:
            raise ValueError("fixed-total objectives cannot be unbounded")
        rows.append(objective)
        caps.append(Q(0))
        labels.append('contrast:nonpositive')
        objective = [Q(0),Q(0)]
        if supplied is _MISSING:
            cert = linear.solve(rows,caps,objective)
    lower = linear.verify(rows,caps,objective,cert)
    if total is not None and lower is not None:
        lower -= total
    if adverse and lower is None:
        raise ValueError("missing adverse completion")
    status = ('inconsistent' if lower is None else 'excluded' if lower>0 else 'unresolved')
    result = dict(status=status,kind=data["kind"],source=data["source"],
                  input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
                  claim="separability across the two legs",thermal_floor=str(f),
                  even_tail_ratio_cap=tail,coherence_cap=str(coherence(data)),
                  test="adverse completion" if adverse else "minimum",
                  contrast_lower=str(lower) if lower is not None and (tail is not None or total is not None) and not adverse else None,
                  variables=["odd","even"],row_order=labels,certificate=cert)
    if total is not None:
        result.update(even_total_upper=str(total),test="minimum with fixed even subtraction")
    if data["schema"]=="qr-comb/1":
        m = data["period"]
        result.update(claim="every factor avoids odd multiples of the selected separation",
                      coordinate=data["coordinate"],period=m,
                      odd_q_pi=f"(2j+1)/{m}",even_q_pi=f"2j/{m}",points_per_grid=m,
                      span_lower=m if status=="excluded" else None)
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("relative parity proof mismatch")
    return result
