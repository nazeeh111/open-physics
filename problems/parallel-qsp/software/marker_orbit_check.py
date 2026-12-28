#!/usr/bin/env python3
"""Read a marker-density proof independently of the chain search.

All interval arithmetic uses integers. The lift and passage to the bulk
limit are mathematical results in the paper, not assertions of this reader.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, gcd
from pathlib import Path
import json


UNIT = 10**10  # center, radius and parameter grid
SCALE = 10**24  # directed enclosure of the series terms
GUARD = 100  # radius allowance in grid units


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def pairs(items):
    out = {}
    for name, value in items:
        need(name not in out, "duplicate key")
        out[name] = value
    return out


def read(path):
    return json.loads(Path(path).read_text(encoding="utf8"), object_pairs_hook=pairs)


def integer(x):
    need(type(x) is int, "exact integer required")
    return x


def atan_bounds(q):
    # End after a negative term, then add one positive term for the upper bound.
    a = sum(Q((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(20))
    return a, a+Q(1, 41*q**41)


@lru_cache(maxsize=1)
def constants():
    """Enclose pi by Machin's identity and e by the exponential series."""
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    lo = (16*a-4*d)*SCALE
    hi = (16*b-4*c)*SCALE
    e0 = sum(Q(1, factorial(i)) for i in range(24))
    e1 = e0+Q(2, factorial(24))
    need(Q(2*8**66, factorial(66))*SCALE < 1, "series remainder")
    need(hi*5 < 16*SCALE, "argument bound")
    return lo//1, -((-hi)//1), e0, e1


def series(delta, alternating):
    """Enclose cosh(2 pi sqrt(delta)/UNIT) or its cosine analogue."""
    need(0 <= delta <= (5*UNIT//4)**2, "angle outside tail bound")
    lo, hi, _, _ = constants()
    numlo, numhi = 4*lo*lo*delta, 4*hi*hi*delta
    divisor = (UNIT*SCALE)**2
    a = b = p = q = SCALE
    for j in range(1, 33):
        d = divisor*2*j*(2*j-1)
        p = (p*numlo)//d
        q = -((-q*numhi)//d)
        if alternating and j % 2:
            a -= q
            b -= p
        else:
            a += p
            b += q
    # The next term is bounded using 8^66/66!, later ratios are below 1/2.
    return a-1, b+1


def radius_box(t, r, lo, hi):
    # Increasing cosh implies the true radius stays within GUARD units.
    t = t % UNIT
    u = min(t, UNIT-t)
    need(u <= r-GUARD and r+GUARD <= 5*UNIT//4, "radius outside proof domain")
    c, d = series(u*u, True)
    _, y = series((r-GUARD)**2-u*u, False)
    z, _ = series((r+GUARD)**2-u*u, False)
    need((y-c)*UNIT**2 < 2*lo*lo*SCALE, "lower radius unproved")
    need((z-d)*UNIT**2 > 2*hi*hi*SCALE, "upper radius unproved")


def chain(rows, sign, k, l, lo, hi):
    need(type(rows) is list and len(rows) == l, "wrong chain length")
    for row in rows:
        need(type(row) is list and len(row) == 2, "bad row")
        t, r = map(integer, row)
        need(0 <= t < (k+1)*UNIT, "center out of range")
        # Radius increases with the parameter. The lower endpoint is
        # difficult for a cover, the upper endpoint for disjoint intervals.
        endpoint = lo if sign < 0 else hi
        radius_box(t, r, endpoint, endpoint)
    t, r = rows[0]
    need(t < UNIT, "reduce starting phase")
    following = rows[1:]+[[t+k*UNIT, r]]
    gaps = []
    for (s, a), (t, b) in zip(rows, following):
        need(s < t, "centers must increase")
        slack = sign*(t-s-a-b)-2*GUARD
        need(slack > 0, "step inequality failed")
        gaps.append(slack)
    return min(gaps)


def check(job, require_e=False):
    keys = {"format", "lower", "upper", "advance", "steps", "cover", "pack"}
    need(type(job) is dict and set(job) == keys, "incorrect fields")
    need(job["format"] == "pqsp-orbit-1", "unsupported proof format")
    lo, hi, k, l = (integer(job[key]) for key in ("lower", "upper", "advance", "steps"))
    need(UNIT < lo <= hi and 1 <= l <= k <= 1000000 and gcd(k, l) == 1, "bad parameters")
    if require_e:
        _, _, a, b = constants()
        need(Q(lo+100, UNIT) <= a <= b <= Q(hi-100, UNIT), "e neighborhood is not certified")
    # The labels reflect their role in the physical test intervals.
    cov = chain(job["cover"], -1, k, l, lo, hi)
    sep = chain(job["pack"], 1, k, l, lo, hi)
    return {"lower": Q(lo, UNIT), "upper": Q(hi, UNIT), "density": Q(l, k),
            "cover_slack": Q(cov, UNIT), "pack_slack": Q(sep, UNIT), "steps": l}


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("proof", type=Path)
    p.add_argument("--e", action="store_true", help="require A = e and its 10^-8 neighborhood")
    args = p.parse_args()
    result = check(read(args.proof), args.e)
    for key, value in result.items():
        print(key, value)


if __name__ == "__main__":
    main()
