"""How many of the same spin pairs have to lose and regain entanglement?"""
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
import json

from .geometry import down, up
from .spectra import _keys, _MISSING, number, same_json, bounds

_GRID = 10**24


def root(x, upper=False):
    """Directed square root, exact if the rational is a square."""
    if x < 0:
        raise ValueError("negative radicand")
    a, b = x.numerator, x.denominator
    i, j = isqrt(a), isqrt(b)
    if i*i == a and j*j == b:
        return Q(i, j)
    return Q(isqrt(a*_GRID**2//b)+int(upper), _GRID)


def cost(a, b, coherence, allowance):
    """Minimum weight using caps a,b on the two target populations.

    The complementary group has coherence at most allowance. See the
    construction in the preprint. Round down in both branches.
    """
    a, b = max(a, b), min(a, b)
    if min(b, allowance) < 0 or coherence > 0 and coherence**2 > a*b:
        raise ValueError("inconsistent populations and coherence")
    delta = coherence-allowance
    if delta <= 0:
        return Q(0)
    v = a*b+delta**2-allowance**2
    x = max(delta, 2*a*delta**2/(v+root(v*v-4*a*b*delta**2, True)))
    return x+delta**2/x


def endpoint(entry, first, m=Q(0), full_rank=False):
    """First endpoint tests Re rho[01,10], second tests Re rho[00,11]."""
    _keys(entry, ("diagonal_caps", "real_coherence_lower"))
    caps = entry["diagonal_caps"]
    if type(caps) is not list or len(caps) != 4:
        raise ValueError("four caps in the order 00, 01, 10, 11 are required")
    p = list(map(number, caps))
    r = number(entry["real_coherence_lower"])
    if min(p) < m or max(p) > 1 or sum(p) < 1 or abs(r) > Q(1, 2):
        raise ValueError("impossible diagonal caps or coherence range")
    a, b, c, d = (p[i] for i in ((1, 2, 0, 3) if first else (0, 3, 1, 2)))
    # Check that at least one physical mean meets the caps and the floor.
    # Put as much mass on a,b as possible and balance subject to both caps.
    s = min(a+b, 1-2*m)
    small = min(a, b, s/2)
    if r > 0 and (small-m)*(s-small-m) < r*r:
        raise ValueError("no physical endpoint satisfies the caps and floor")
    if full_rank and (min(p) <= 0 or (r >= 0 and small*(s-small) <= r*r)):
        raise ValueError("full rank is incompatible with the endpoint caps")
    k = root(c*d, True)
    w = cost(a, b, r, k)
    # A different allowance is needed for the *observed* YY signal.
    # After removing m I the opposite block has less diagonal mass.
    # Reserve enough trace to carry r on the target first. Relaxing a
    # negative r to zero for that trace constraint only is conservative.
    pos = max(Q(0), r)
    avail = min(a, b)-m
    reserve = 2*pos if avail >= pos else avail+pos**2/avail
    other = min(c+d-2*m, 1-4*m-reserve)
    side = min(c-m, d-m, other/2)
    signal = 2*(r-root(side*(other-side), True))
    return w, max(4*m-1, signal), dict(target="01,10" if first else "00,11",
                            required_YY_sign="positive" if first else "negative",
                            opposite_coherence_cap=up(k, 12),
                            linear_fraction_lower=down(2*max(Q(0), r-k), 12),
                            fraction_lower=down(w, 12))


def _at_zero(m, eps, moment):
    """Upper bound valid even when exact separability cannot be forced."""
    def holds(n):
        return eps+moment*(1-4*m)/(1-2*m+2*n) <= 2*(m+n)
    if holds(Q(0)):
        return Q(0)
    lo, hi = Q(0), Q(1, 2)
    for _ in range(48):
        mid = (lo+hi)/2
        if holds(mid):
            hi = mid
        else:
            lo = mid
    return hi


def evaluate(start, end, tv, span, path):
    _keys(path, ("regularity", "eigenvalue_floor", "cross_norm_upper",
                 "measured_y_abs_upper", "yy_slope_per_T_upper"))
    reg = path["regularity"]
    if reg not in ("unspecified", "continuous", "continuous-full-rank"):
        raise ValueError("state the regularity of individual pair paths")
    m, e, b = (number(path[k]) for k in ("eigenvalue_floor", "cross_norm_upper", "measured_y_abs_upper"))
    l = path["yy_slope_per_T_upper"]
    slope = None if l is None else number(l)
    if (not 0 <= m <= Q(1, 4) or not 0 <= tv <= 1 or not 0 <= e <= 1
            or not 0 <= b <= 1 or span <= 0 or
            (slope is not None and (slope < 0 or reg == "unspecified"))):
        raise ValueError("check the floor, leakage, slope, field span and sampling bounds")
    strict = reg == "continuous-full-rank"
    w, plus, early = endpoint(start, True, m, strict)
    v, minus, late = endpoint(end, False, m, strict)
    matched = max(Q(0), w+v-1-tv)
    # Decompose the two sampling measures into a common part and
    # disjoint residues. On each single label |YY| <= 1 - 4m.
    diameter = 2*(1-4*m)
    if slope is not None and plus+minus > (1-tv)*min(diameter, slope*span)+diameter*tv:
        raise ValueError("the endpoint contrast change exceeds the supplied slope and sampling budgets")
    cap = _at_zero(m, e, b)
    radius = 2*m-b*(1-4*m)/(1-2*m)
    half = root(radius*radius-e*e) if radius >= e else Q(0)
    width = None
    if not matched:
        status = "no forced overlap"
    elif reg == "unspecified":
        status = "opposite endpoint signs only"
    elif cap:
        status = "bounded negativity at reversal"
    elif radius > e or (not m and reg == "continuous-full-rank"):
        status = "separable interval"
    else:
        status = "separable point"
    if matched and slope is not None:
        if not slope or 2*half >= slope*span:
            raise ValueError("no room between entangled endpoints for the forced crossing")
        if half:
            width = 2*half/slope
    confirmed = matched if status in ("separable point", "separable interval") else Q(0)
    return dict(status=status, start=early, end=late, sampling_tv_upper=str(tv),
                matched_endpoint_fraction_lower=down(matched, 12),
                loss_and_return_fraction_lower=down(confirmed, 12),
                negativity_upper_at_YY_zero=up(cap, 12) if reg != "unspecified" and matched else None,
                separable_Y_Y_half_width_lower=down(half, 16) if confirmed else None,
                field_width_T_lower_per_matched_pair=down(width, 16) if width else None,
                field_averaged_fraction_lower=down(width*matched/span, 16) if width else None)


def report(data, supplied=_MISSING):
    _keys(data, ("schema", "kind", "source", "assumptions", "sample", "basis", "field_T",
                 "temperature_K", "sampling_tv_upper", "start", "end", "path"))
    if (data["schema"] != "qr-revival/1" or
            data["kind"] not in ("measurement", "summary", "design", "fit", "simulation") or
            not all(type(data[k]) is str and data[k].strip()
                    for k in ("source", "assumptions", "basis", "sample"))):
        raise ValueError("supply the sampling, basis and evidence for this sweep")
    a, b = bounds(data["field_T"])
    temp = number(data["temperature_K"])
    if temp < 0:
        raise ValueError("use nonnegative temperature")
    out = evaluate(data["start"], data["end"], number(data["sampling_tv_upper"]), b-a, data["path"])
    for k in ("field_T", "temperature_K", "basis", "sample", "kind", "source", "assumptions"):
        out[k] = data[k]
    out["input_sha256"] = sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    if supplied is not _MISSING and not same_json(out, supplied):
        raise ValueError("loss and return report mismatch")
    return out
