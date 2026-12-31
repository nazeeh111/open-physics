"""Independent checker for near-end roots. Run with --exact to require K-optimality."""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import ceil, factorial, gcd, isqrt
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique(seq):
    result = {}
    for k, v in seq:
        require(k not in result, "duplicate field")
        result[k] = v
    return result


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def parse(spec):
    require(type(spec) is dict and set(spec) == {"den", "slopes"}, "input fields")
    d, data = spec["den"], spec["slopes"]
    require(type(d) is int and d > 0, "denominator")
    require(type(data) is list and len(data) >= 2, "list")
    seen = set()
    for pair in data:
        require(type(pair) is list and len(pair) == 2, "pair")
        a, m = pair
        require(type(a) is int and d <= abs(a) and 16 * abs(a) <= 17 * d, "slope")
        require(type(m) is int and m > 0, "multiplicity")
        require(a not in seen, "combine repeated slopes")
        seen.add(a)
    v, sizes = zip(*data)
    q = sum(m for a, m in data if a > 0)
    require(q > 0 and q % 2 == 0 and sum(sizes) == 2 * q, "balanced signs")
    require(sum(a * m for a, m in data) == 0, "center slope")
    return d, v, sizes, q


def all_counts(values, sizes, q, limit=240000):
    """New dictionary per type. Count distinct multiplicity rows, saturating at 3."""
    state = {(0, 0): 1}
    left = sum(sizes)
    peak = 1
    for a, m in sorted(zip(values, sizes), key=lambda t: t[1]):
        left -= m
        new = {}
        for (taken, val), count in state.items():
            for c in range(max(0, q - taken - left), min(q - taken, m) + 1):
                key = taken + c, val + c * a
                new[key] = min(3, new.get(key, 0) + count)
                require(len(new) <= limit, "verification state limit")
        state = new
        peak = max(peak, len(state))
    choices = {}
    for (taken, val), count in state.items():
        require(taken == q, "count DP")
        choices[abs(val)] = min(3, choices.get(abs(val), 0) + count)
    return choices, peak


def log_norm(v, m, d, q):
    """For either factor. Rational Taylor value and a derivative residual bound."""
    first = sum(a * b for a, b in zip(v, m, strict=True))
    if first == 0:
        return Q(0), Q(0)
    second = sum(a * a * b for a, b in zip(v, m, strict=True))
    # y = x / d for the physical trial point x = sum(z) / sum(z^2), z = a/d.
    y = Q(first, second)
    w = max(map(abs, v)) * abs(y)
    require(w <= Q(1, 8), "Taylor interval")
    p = 14
    value = derivative = Q(0)
    powers = list(m)
    for j in range(1, p + 1):
        powers = [c * a for a, c in zip(v, powers, strict=True)]
        signed = sum(powers) * (1 if j % 2 else -1)
        value += signed * y**j / j
        derivative += signed * y ** (j - 1) / d
    error = q * w ** (p + 1) / ((p + 1) * (1 - w))
    residual = abs(derivative) + q * Q(17, 16) * w**p / (1 - w)
    return max(Q(0), value - error), value + error + residual**2 / q


def exp_price(z, upper):
    require(0 <= z <= Q(1, 10), "small nonnegative exponent")
    value = sum(z**i / factorial(i) for i in range(12))
    return value + z**12 / factorial(12) / (1 - z / 13) if upper else value


def show(x, up, digits=16):
    n = x * 10**digits
    y = ceil(n) if up else n.numerator // n.denominator
    return str(y // 10**digits) + "." + str(y % 10**digits).zfill(digits)


def verify(spec, proof, exact=False):
    d, v, m, q = parse(spec)
    require(type(proof) is dict and set(proof) == {"input", "row", "rule"}, "fields")
    parse(proof["input"])
    require(proof["input"] == spec, "wrong input")
    row = proof["row"]
    require(type(row) is list and len(row) == len(m), "row length")
    other = []
    for a, b in zip(row, m, strict=True):
        require(type(a) is int and 0 <= a <= b, "inventory")
        other.append(b - a)
    require(sum(row) == q and sum(other) == q, "capacity")
    S = abs(sum(a * t for a, t in zip(v, row, strict=True)))
    delta = Q(max(map(abs, v)), d) - 1
    require(2 * S <= delta * d, "outside short-slope range")
    mu = Q(sum(a * a * b for a, b in zip(v, m, strict=True)), 2 * q * d * d)
    rule = proof["rule"]
    choices = {}
    states = 0
    exact_choice = S == 0
    if rule == "unit":
        require(S == 0, "not stationary")
    elif rule == "residue":
        step = gcd(*(a - v[0] for a in v))
        off = (q * v[0]) % step
        require(S == min(off, step - off), "residue gap")
    elif rule == "one":
        require(len(v) == 3, "one-outlier dimension")
        i = m.index(q) if q in m else -1
        require(i >= 0, "reference count")
        side = sorted((abs(a), b) for j, (a, b) in enumerate(zip(v, m)) if j != i)
        (base, count), (top, one) = side
        require(sorted([count, one]) == [1, q - 1], "outlier")
        require(2 * S == top - base and 2 * row[i] == q, "outlier counts")
        exact_choice = True
    elif rule == "reachable":
        if S:
            choices, states = all_counts(v, m, q)
        else:
            choices = {0: 1}
        require(min(choices) == S, "smaller slope reachable")
        if S and choices[S] == 2:
            # The two rows are complements. Any other slope is separated by this test.
            gap = min((t for t in choices if t > S), default=None)
            exact_choice = (
                gap is None or (1 - 12 * delta**2) * gap**2 > (1 + 12 * delta**2) * S**2
            )
    else:
        raise ValueError("unknown proof")
    require(not exact or exact_choice, "proved slope only")
    p0 = Q(S, d) ** 2 / (q * mu)
    lo, hi = p0 * (1 - 12 * delta**2), p0 * (1 + 12 * delta**2)
    bins = [log_norm(v, a, d, q) for a in [row, other]]
    left = max(lo, bins[0][0] + bins[1][0])
    right = min(hi, bins[0][1] + bins[1][1])
    require(0 <= left <= right <= Q(1, 40), "inconsistent continuous bounds")
    best = left if exact_choice else lo
    low, high = exp_price(best, False), exp_price(right, True)
    trials = 73780 * q
    serial = None
    if q >= 256:
        # q * tau_q <= 7 * 512 * 2^-32 by blocks of eight.
        serial = ceil(73780 * (1 + Q(14 * 512, 1 << 32)) ** 2)
    bias = max(3 * delta**2 / isqrt(q) + Q(3, q), Q(32, q * q))
    return {
        "q": q,
        "types": len(v),
        "rule": rule,
        "slope": str(Q(S, d)),
        "exact_choice": exact_choice,
        "peak_states": states,
        "log_norms": [[str(l), str(u)] for l, u in bins],
        "log_min": [str(best), str(right)],
        "K_lo": show(low, False),
        "K_hi": show(high, True),
        "K_row_lo": show(exp_price(left, False), False),
        "trials_lo": ceil(trials * low**4),
        "trials_hi": ceil(trials * high**4),
        "serial_hi": serial,
        "gaussian_bias_hi": show(bias, True, 10),
    }


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("input")
    p.add_argument("proof")
    p.add_argument("--exact", action="store_true")
    a = p.parse_args()
    print(json.dumps(verify(read(a.input), read(a.proof), a.exact), indent=2))
