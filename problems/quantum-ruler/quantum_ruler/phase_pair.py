"""Sign of one spatial Fourier coefficient at unknown common gain."""
from hashlib import sha256
import json

from .spectra import _keys, _MISSING, same_json, bounds, number


def report(data, supplied=_MISSING):
    _keys(data, ("schema", "kind", "source", "assumptions", "component", "displacement",
                 "temperature_K", "field_T", "in_phase", "opposite_phase",
                 "relative_gain", "difference_nuisance"))
    if (data["schema"] != "qr-phase-pair/1" or
            data["kind"] not in ("measurement", "summary", "design", "fit", "simulation") or
            not all(type(data[k]) is str and data[k].strip()
                    for k in ("source", "assumptions", "component", "displacement"))):
        raise ValueError("name the measurement, target displacement and positive contrast convention")
    a, b, g, d = map(bounds, (data[k] for k in
                      ("in_phase", "opposite_phase", "relative_gain", "difference_nuisance")))
    if number(data["temperature_K"]) < 0 or min(a[0], b[0]) < 0 or g[0] <= 0:
        raise ValueError("need nonnegative temperature and intensities and positive relative gain")
    number(data["field_T"])
    lo, hi = a[0]-g[1]*b[1]-d[1], a[1]-g[0]*b[0]-d[0]
    out = dict(sign="positive" if lo > 0 else "negative" if hi < 0 else "unresolved",
               gain_scaled_contrast=list(map(str, (lo, hi))),
               scope="Sign of the weighted pair component only. A positive response coefficient is assumed.",
               kind=data["kind"], source=data["source"], assumptions=data["assumptions"],
               target=data["displacement"], component=data["component"],
               input_sha256=sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out, supplied):
        raise ValueError("spatial contrast report mismatch")
    return out
