"""Family-wise Poisson envelopes for integrated foreground and dark counts."""
from fractions import Fraction as Q
from math import isqrt
from hashlib import sha256
import json
from .spectra import _MISSING, require_report, same_json
from .spectra import _keys, bounds, number, analyze, verify


def _tail(n, risk):
    # Two sides, one Poisson count per variable, no independence assumption.
    target = 2*n/risk
    if risk < Q(1,10**30):
        raise ValueError("risk below supported range")
    for t in range(1,160):
        term = s = Q(1)
        for k in range(1,180):
            term *= Q(t,k)
            s += term
            if s >= target:
                return t
    raise ArithmeticError("inadequate exponential bound")


def poisson_window(y, t):
    """Integer outward inverse Poisson bounds at fixed log-tail parameter t."""
    if type(y) is not int or y < 0 or type(t) is not int or t <= 0:
        raise ValueError("counts must be nonnegative integers")
    k = isqrt(2*y*t)
    w = k if k*k == 2*y*t else k+1
    return max(0,y-w-t), y+w+2*t


def reduce_counts(raw):
    """Propagate foreground - scaled background and positive monitor bounds."""
    risk = number(raw['family_risk'])
    if raw['schema'] != 'qr-counts/1' or not 0 < risk < 1 or not raw['observations']:
        raise ValueError("need qr-counts/1 and a positive family risk below one")
    out = {k:v for k,v in raw.items() if k not in ('family_risk','observations')}
    out['schema'] = 'qr-spectrum/1'
    out['observations'] = []
    t = _tail(2*len(raw['observations']),risk)
    for ob in raw['observations']:
        _keys(ob, ('id','foreground','background','background_ratio',
                   'counts_per_unit','response'), ('offsets',))
        f = poisson_window(ob['foreground'], t)
        b = poisson_window(ob['background'], t)
        z = bounds(ob['background_ratio'])
        norm = bounds(ob['counts_per_unit'])
        if z[0] < 0 or norm[0] <= 0:
            raise ValueError("invalid exposure or monitor interval")
        candidates = [(a-c*d)/q for a in f for c in b for d in z for q in norm]
        y = {k:ob[k] for k in ('id','response','offsets') if k in ob}
        y['bounds'] = [str(min(candidates)),str(max(candidates))]
        out['observations'].append(y)
    return out, t


def count_report(raw, supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    data, t = reduce_counts(raw)
    if supplied is _MISSING:
        report = analyze(data)
    else:
        report = supplied['spectrum_report']
        verify(data, report)
    result = dict(analysis='Poisson envelope',family_risk=str(number(raw['family_risk'])),
                  input_sha256=sha256(json.dumps(raw,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
                  tail_parameter=t, intervals=data, spectrum_report=report)
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("count reduction differs")
    return result
