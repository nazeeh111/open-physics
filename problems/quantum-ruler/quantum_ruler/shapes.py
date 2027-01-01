"""A test of the leg split with independently normalized neutron channels.

The only measured ratios compare low and high weight within a parity
channel. Absolute intensity and unobserved high-energy tails drop out.
The price is a bound on the even first moment, as stated in the paper.
"""
from hashlib import sha256
from fractions import Fraction as Q
from math import isqrt, floor
import json

from .geometry import down, up
from .spectra import _keys, _MISSING, number, same_json, thermal_floor

def kernel(rungs):
    """Upper bound on mean [-cos q]_+ (1-cos q) on the stated grid."""
    if rungs is not None and (type(rungs) is not int or rungs < 2 or rungs % 2):
        raise ValueError("supply the even circumference or null for a bulk integral")
    if rungs == 2:
        return Q(1)
    low = Q("3.14159265358979")
    if rungs is not None and rungs % 4 == 2:
        low -= Q("3.14159265358980")**3/(6*rungs**2)
    return Q(1, 4)+1/low


def test(temp, exchange, even, odd, low_even, low_odd, error, rungs):
    temp, exchange, even, odd, low_even, low_odd, error = map(
        Q, (temp, exchange, even, odd, low_even, low_odd, error))
    if min(temp, exchange, even, odd) <= 0 or min(low_even, low_odd, error) < 0 or error >= 1:
        raise ValueError("use positive temperature, exchange and edges, valid ratios and 0 <= error < 1")
    # Weight h(q)=max(-cos(q),0). For the even moment take one power
    # of tanh, and for the odd Fisher term take the square.
    a = thermal_floor(even, temp)
    tau = Q(isqrt(floor(a*10**28)), 10**14)
    r = thermal_floor(odd, temp)/(1+low_odd)
    lhs = (1-error)*even*tau/(1+low_even)
    cost = exchange*kernel(rungs)
    # Multiply the deciding inequality by r. This also covers an
    # unresolved thermal floor of zero without division.
    passed = r*lhs > cost*(1+r)
    return dict(odd_filter_lower=down(r, 14), even_energy_after_error_lower_meV=down(lhs, 14),
                leg_ceiling_upper_meV=up(cost*(1+r)/r, 14) if r else None,
                even_ratio_strictly_below=down((1-error)*even*tau*r/(cost*(1+r))-1, 14),
                status="independent legs excluded" if passed else "open")


def report(data, supplied=_MISSING):
    fields = ("temperature_upper_K", "leg_exchange_upper_meV", "even_edge_meV", "odd_edge_meV",
              "even_low_to_retained_upper", "odd_low_to_retained_upper", "relative_moment_allowance")
    _keys(data, ("schema", "kind", "source", "assumptions", "even_retained_positive", "periodic_rungs", *fields))
    if (data["schema"] != "qr-shapes/1" or data["kind"] not in ("measurement", "design", "simulation")
            or not all(type(data[k]) is str and data[k].strip() for k in ("source", "assumptions"))
            or data["even_retained_positive"] is not True):
        raise ValueError("require positive retained even signal with stated provenance and moment hypothesis")
    rungs = data["periodic_rungs"]
    result = test(*(number(data[k]) for k in fields), rungs=rungs)
    out = dict(kind=data["kind"], assumptions=data["assumptions"], source=data["source"], kernel="max(-cos(q),0), trace divided by three",
               periodic_rungs=rungs, kernel_upper=up(kernel(rungs), 14),
               **result, input_sha256=sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out, supplied):
        raise ValueError("two-channel shape report mismatch")
    return out


def example():
    return dict(schema="qr-shapes/1", kind="design", periodic_rungs=None, source="DIMPY design in docs/plateau.md",
                assumptions="Equilibrium spin ladder. True energies and the momentum kernel are calibrated. "
                            "Both low allowances include elastic and missing weight in their own channel. "
                            "The weighted even first moment satisfies the one-sided bound in the paper.",
                temperature_upper_K=".10", leg_exchange_upper_meV="1.48", even_edge_meV="1.8",
                odd_edge_meV=".25", even_low_to_retained_upper=".03", odd_low_to_retained_upper=".01",
                relative_moment_allowance=".02", even_retained_positive=True)
