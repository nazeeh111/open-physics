"""Calibrated endpoint examples with a user-chosen cap and exact optimum.

Use Python 3.10 or newer. By default generate the requested certificate on
stdout. Supply --check FILE to verify a saved certificate for that instance.
All output comparisons use integers and rational numbers.
"""

import argparse
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import json


DEN = 1 << 48
SCALE = 10**9
VERSION = "endpoint-cap-1"


def need(condition, message):
    if not condition:
        raise ValueError(message)


def parameters(n, k, q, d):
    need(all(type(j) is int for j in (n, k, q)), "integer sizes required")
    need(n >= 16 and k >= 2 and 1 <= q <= n and n <= k*q, "infeasible sizes")
    need(type(d) in (int, Q) and 0 <= d and n*d*d <= 1, "invalid distance")
    return Q(n) if d == 0 else min(Q(n), 1 / Q(d))


def ratio(j):
    """Squared ordinary endpoint ratio at a = j / DEN."""
    return (DEN + j)**2 + DEN**2, (DEN - j)**2 + DEN**2


def below(n, target, j):
    if j == 0:
        return target >= 1
    a, b = ratio(j)
    # A single positive term in (1 + (a-b)/b)^(n-1) suffices when
    # the grid step is large relative to the calibration. This also
    # avoids materializing a huge power just to bracket index zero.
    if n >= 33 and comb(n-1, 32) * (a-b)**32 > n*n * b**32:
        return False  # target <= n
    return a**(n - 1) * target.denominator**2 <= b**(n - 1) * target.numerator**2


def search(n, target):
    lo, hi = 0, DEN // 4
    need(below(n, target, lo) and not below(n, target, hi), "initial calibration")
    while lo + 1 < hi:
        j = (lo + hi) // 2
        if below(n, target, j):
            lo = j
        else:
            hi = j
    return lo


def generate(n, k, q, d):
    limit = parameters(n, k, q, d)
    j = search(n, limit)
    a, b = ratio(j)
    r = Q(a, b)
    u, v = r.numerator**(n - q), r.denominator**(n - q)
    full, tail = divmod(n - q, q)
    return {
        "format": VERSION,
        "degree": n,
        "slots": k,
        "cap": q,
        "distance": str(Q(d)),
        "grid_index": j,
        "grid_denominator": DEN,
        "marked_degree": q,
        "ordinary_full_slots": full,
        "ordinary_final_degree": tail,
        "constant_slots": k - 1 - full - int(tail > 0),
        "B_squared": str(r),
        "K_squared_exponent": n - q,
        "floor_K_times_10_to_9": isqrt(SCALE**2 * u // v),
        "sufficient_trials": (80000 * u**2 + v**2 - 1) // v**2,
    }


def verify(n, k, q, d, data):
    limit = parameters(n, k, q, d)
    expected = {
        "format": VERSION, "degree": n, "slots": k, "cap": q,
        "distance": str(Q(d)), "grid_denominator": DEN,
    }
    fields = {"grid_index", "marked_degree", "ordinary_full_slots",
              "ordinary_final_degree", "constant_slots", "B_squared",
              "K_squared_exponent", "floor_K_times_10_to_9", "sufficient_trials"}
    need(type(data) is dict and set(data) == set(expected) | fields, "fields")
    need(all(type(v) is int for key, v in data.items()
             if key not in ("format", "distance", "B_squared")), "integer field")
    need(all(data[key] == v for key, v in expected.items()), "parameters")
    j = data["grid_index"]
    need(0 <= j < DEN // 4, "grid index")
    need(below(n, limit, j) and not below(n, limit, j+1), "wrong bracket")

    # The peak proof in Section 2.3 works at every calibrated lower bound.
    # At x=1-y, the attenuation is at most exp(-(n-1)y/4).
    # Use e>8/3 and exp(4)>40. The true peak is at -1.
    x = Q(j, DEN)
    r = ((1+x)**2 + 1) / ((1-x)**2 + 1)
    need(1 <= r and str(r) == data["B_squared"], "ordinary ratio")
    need(2*(1+2*x) >= (1+x)**2 + 1, "attenuation")
    need(max(d*limit, Q(3*n, 2*(n-1))) < 2-d, "peak comparison")
    # A marked group, some full ordinary groups and at most one remainder.
    full = data["ordinary_full_slots"]
    tail = data["ordinary_final_degree"]
    unused = data["constant_slots"]
    need(data["marked_degree"] == q and 0 <= tail < q and min(full, unused) >= 0,
         "slot sizes")
    need(1 + full + int(tail > 0) + unused == k and (1 + full)*q + tail == n,
         "slot count")
    # The marked group takes q-1 ordinary roots, the most it can contain.
    # Every other ordinary root contributes exactly B to the cost.
    need(data["K_squared_exponent"] == full*q + tail == n-q, "cost exponent")
    u, v = r.numerator**(n-q), r.denominator**(n-q)
    m = data["floor_K_times_10_to_9"]
    need(m >= 0 and m*m*v <= SCALE*SCALE*u < (m+1)**2*v, "cost bracket")
    t = data["sufficient_trials"]
    need((t-1)*v*v < 80000*u*u <= t*v*v, "trial ceiling")


def distinct(pairs):
    obj = dict(pairs)
    need(len(obj) == len(pairs), "duplicate JSON field")
    return obj


def load(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=distinct)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degree", type=int, help="amplitude degree n, at least 16")
    parser.add_argument("slots", type=int, help="number k of slots, at least 2")
    parser.add_argument("cap", type=int, help="degree cap q with q <= n <= kq")
    parser.add_argument("distance", type=Q, help="0 <= d <= 1/sqrt(n), e.g. 1/64")
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    params = (args.degree, args.slots, args.cap, args.distance)
    record = load(args.check) if args.check else generate(*params)
    verify(*params, record)
    if args.check:
        print("Verified optimum, factor degrees, parameter and trial bound.")
    else:
        print(json.dumps(record, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, ZeroDivisionError, OSError) as error:
        raise SystemExit(str(error)) from error
