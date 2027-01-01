"""One local two-outcome measurement for witnessing a spin interval.

Givens rotations of the Y Majoranas turn a finite signed string sum into
one Pauli reading. Probability bounds use a fixed test supermartingale.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd
import json

from .interval import budget, weight, coefficients, _root, _floor, _ceil, ONE, Z
from .geometry import down, up
from .spectra import _keys, _MISSING, number, same_json


def direction(lam, radius):
    """Return a primitive integer vector, to be divided by its Euclidean norm."""
    if type(radius) is not int or not 1 <= radius <= 100:
        raise ValueError("use radius from 1 to 100 for the finite probe")
    coeff = coefficients(lam, radius+1)
    vec = [round(coeff[-j]*10**14) for j in range(-radius, radius+1)]
    divisor = gcd(*vec)
    vec = [a//divisor for a in vec]
    norm2 = sum(a*a for a in vec)
    # A normalized candidate is tested against the exact infinite row,
    # so rounding the submitted integer coefficients incurs no hidden cost.
    dot = sum(a*coeff[-j] for j, a in enumerate(vec, -radius))
    dot -= Q(sum(map(abs, vec)), 10**44)
    if dot <= 0:
        raise ArithmeticError("orientation of the finite probe was lost")
    overlap = _floor(dot/_root(Q(norm2)))
    return vec, norm2, _root(2*(1-overlap))


def _log_penalty(r):
    """Upper bound for -log(1-r) by a positive series with a geometric tail."""
    y = r/(2-r)
    k = 80
    v = sum(2*y**(2*j+1)/(2*j+1) for j in range(k))
    v += 2*y**(2*k+1)/((2*k+1)*(1-y*y))
    return _ceil(v)


def bound(trials, misses, rate, log_risk, efficiency, undercount):
    if (type(trials) is not int or type(misses) is not int or not 0 <= misses <= trials or
            not trials or type(log_risk) is not int or not 1 <= log_risk <= 100):
        raise ValueError("positive trial count, valid misses and integer risk exponent required")
    if not 0 < rate < 1 or not 0 < efficiency <= 1 or not 0 <= undercount <= 1:
        raise ValueError("choose rate inside (0,1), positive efficiency and bounded undercount")
    observed = min(ONE, (log_risk+_log_penalty(rate)*misses)/(rate*trials))
    return min(ONE, (observed+undercount)/efficiency)


def report(data, supplied=_MISSING):
    _keys(data, ("schema", "kind", "source", "assumptions", "ensemble", "interval_sites",
                 "test_ratio", "radius", "trials", "misses", "bet_fraction", "log_risk",
                 "detection_floor", "additive_miss_upper", "predeclared"))
    if (data["schema"] != "qr-mode/1" or data["kind"] not in ("design", "simulation", "measurement")
            or data["ensemble"] not in ("stationary", "uniform-origins")
            or not all(type(data[k]) is str and data[k].strip() for k in ("source", "assumptions"))
            or data["predeclared"] is not True):
        raise ValueError("supply the fixed probe, error and betting rule, with provenance")
    lam, n = number(data["test_ratio"]), data["interval_sites"]
    if type(n) is not int or n < 4:
        raise ValueError("an interval needs at least four sites in this test")
    v, norm, residual = direction(lam, data["radius"])
    p = bound(data["trials"], data["misses"], number(data["bet_fraction"]), data["log_risk"],
              number(data["detection_floor"]), number(data["additive_miss_upper"]))
    # A finite non-monomial Fourier row cannot score exactly one in
    # a stationary state. Parseval supplies a necessary probability
    # floor. The infinite reference gives a feasible probability cap.
    norm1 = sum(map(abs, v))
    off = sum(sum(x*y for x, y in zip(v, v[j:]))**2 for j in range(1, len(v)))
    lower = Q(off, 2*norm)/(_root(Q(norm))+norm1)**2
    d = _ceil((residual+2*_root(p))**2)
    width, h = (32, 12) if lam < Q(".72") else (48, 23)
    width = min(width, n)
    plan = budget(lam, lam, d, width, min(h, (width-1)//2))
    w = weight(plan, n)
    if p < lower:
        status = "incompatible at stated risk"
    elif p < residual**2/4:
        status = "feasibility unresolved"
    else:
        status = "genuinely entangled" if w else "open"
    out = dict(kind=data["kind"], source=data["source"], ensemble=data["ensemble"],
               target="mean of premeasurement states conditional on the history used for calibration, "
                      "averaged over trials and the stated origin law",
               negative_probability_upper=up(p, 20), risk_upper="exp(-"+str(data["log_risk"])+")",
               coefficients=v, norm_squared=str(norm), row_error_upper=up(residual, 24),
               defect_upper=up(d, 32), interval_sites=n, genuine_weight_lower=down(w, 14),
               physical_floor=down(lower, 27), reference_upper=up(residual**2/4, 27),
               status=status, proof=plan,
               input_sha256=sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
    if status in ("incompatible at stated risk", "feasibility unresolved"):
        out.pop("proof")
        out["genuine_weight_lower"] = None
    if supplied is not _MISSING and not same_json(out, supplied):
        raise ValueError("finite-mode report mismatch")
    return out


def example():
    return dict(schema="qr-mode/1", kind="design", ensemble="stationary",
                source="Hypothetical finite probe in docs/interval.md",
                assumptions="The same predeclared translated spin probe is measured in each trial. "
                            "The conditional observed probability of a minus sign is at least "
                            "0.95 times its ideal probability less 1e-7.",
                interval_sites=100, test_ratio=".655", radius=12,
                trials=1000000, misses=1, bet_fraction=".75", log_risk=5,
                detection_floor=".95", additive_miss_upper=".0000001", predeclared=True)
