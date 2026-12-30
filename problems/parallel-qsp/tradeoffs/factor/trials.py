"""Continuous cost intervals and sufficient budgets for specified readouts.

All estimates here assume independent ideal cyclic trials using k fresh
copies of rho. None bounds the complexity of general quantum algorithms.
"""

from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, localcontext
from fractions import Fraction as Q
from math import ceil, floor, isqrt

from check import insist
from plan_check import log_upper


def rounded(value, lower=False):
    with localcontext() as ctx:
        ctx.prec = 16
        ctx.rounding = ROUND_FLOOR if lower else ROUND_CEILING
        x = Q(value)
        return str(Decimal(x.numerator) / Decimal(x.denominator))


def bounds(interval):
    a, b = interval
    return [rounded(a, True), rounded(b)]


def costs(squared):
    """Take rational lower and upper bounds for the squared normalized cost."""
    a, b = map(Q, squared)
    insist(1 <= a <= b, "invalid squared cost")
    t = 10**18
    lo = isqrt(floor(a * t * t))
    hi = isqrt(floor(b * t * t))
    return dict(
        K=bounds((Q(lo, t), Q(hi + (hi * hi < b * t * t), t))),
        K2=bounds((a, b)),
        K4=bounds((a * a, b * b)),
    )


def trials(amplitude, params, bias=0):
    eta, delta, tail = params
    e = eta - tail - bias
    if e <= 0:
        return None
    # Range [-amplitude,+amplitude] for the signed payoff.
    return str(ceil(2 * log_upper(2 / delta) * amplitude**2 / e**2))


def ideal(squared, depth, params):
    return dict(
        kind="normalized",
        depth_upper=depth,
        range_runs=trials(Q(squared[1]), params),
        multiplier_upper=rounded(squared[1]),
    )


def compiled(target, record, params, normalize):
    """Handle normalization of the expanded product as a separate error."""
    e = Q(record["bias"])
    r = Q(record["rounding"])
    a = Q(record["implemented"])
    out = dict(
        kind="coefficients",
        response_error_upper=rounded(e),
        rounding_upper=rounded(r),
        compiled_multiplier=bounds((a, a)),
        depth_upper=2 * target["q"],
    )
    if normalize:
        lo, hi = map(Q, record["response_norm"])
        insist(e == 0 and hi >= lo > 0, "invalid root expansion")
        # ||A p/U - R/||R|||| <= r/U + 1 - L/U
        a /= hi
        bias = (hi - lo + r) / hi
        out.update(
            kind="normalized-expansion", raw_response_norm=bounds((lo, hi)), divisor=str(hi)
        )
    else:
        bias = e + r
    out.update(
        payoff_multiplier=str(a), bias_upper=rounded(bias), range_runs=trials(a, params, bias)
    )
    return out


def decimal_to_dyadic(interval, bits=80):
    l, h = map(Q, interval)
    return floor(l * (1 << bits)), ceil(h * (1 << bits))


def cluster_data(report, k, q):
    """Adapt fifteen-place log enclosures from the real-site checker."""
    chosen = report["chosen"]
    band = report.get("minimum", {}).get("log_K")
    exact = (
        report.get("minimum", {}).get("exact_choice", False)
        or q == 1
        or Q(chosen["log_K"][1]) == 0
    )
    log = decimal_to_dyadic(chosen["log_K"])
    optimum = log if exact else decimal_to_dyadic(band) if band else (0, log[1])
    rows = [
        dict(times=1, counts=u, log_norm=decimal_to_dyadic(v))
        for u, v in zip(chosen["rows"], chosen["slot_log_norms"], strict=True)
    ]
    insist(len(rows) == k, "invalid cluster record")
    return dict(
        complete=bool(band) or exact,
        exact_choice=exact,
        criterion=chosen["name"],
        rows=rows,
        log_full=decimal_to_dyadic(report["log_norm"]),
        log_K=dict(denominator_power=80, chosen=log, minimum=optimum),
    )


def pricing_data(report):
    norms = report["log_norms"]
    rows = [
        dict(times=1, counts=u, log_norm=v)
        for u, v in zip(report["rows"], norms["factors"], strict=True)
    ]
    return dict(report, criterion="price tree", rows=rows, log_full=norms["product"])


def logarithmic(report, k, params, bits=48):
    """Safe finite divisors for repeated factors, also when k is enormous."""
    from resources import _bias, _exp, _risk_log, _round, _runs, _show

    # Round every multiplication in the product upward. The extra digits
    # compensate for possible accumulation over k factors. Safety follows
    # from the computed bias interval even if that allowance is too small.
    # ceil(bits * log10(2)), with a rational upper for log10(2).
    places = max(18, (bits * 30103 + 99999) // 100000 + 3)
    digits = places + len(str(k))
    cost = report["log_K"]
    b = cost["denominator_power"]
    eta, delta, tail = params
    risk = _risk_log(delta, places)
    rows = report["rows"]
    insist(sum(u["times"] for u in rows) == k, "bad table multiplicities")

    def interval(pair, power=1, places=places):
        l, h = pair
        return _exp(power * l, b, places)[0], _exp(power * h, b, places)[1]

    def show(pair):
        return list(map(_show, pair))

    def scales(band):
        return {key: show(interval(band, j)) for key, j in (("K", 1), ("K2", 2), ("K4", 4))}

    def product(u, v):
        a, e = u
        c, f = v
        return _round(a * c, 1, e + f, digits, True)

    def power(v, t):
        result = (1, 0)
        while t > 0:
            if t & 1:
                result = product(result, v)
            t //= 2
            if t:
                v = product(v, v)
        return result

    total = (1, 0)
    upper = 0
    checked = []
    for entry in rows:
        l, h = entry["log_norm"]
        times = entry["times"]
        bounds_ = interval((l, h), places=digits)
        checked.append(dict(entry, divisor=_show(bounds_[1]), norm=show(bounds_)))
        upper += h * times
        total = product(total, power(bounds_[1], times))
    full = report["log_full"]
    denom = interval(full, places=digits)
    score = _exp(2 * max(0, upper - full[1]), b, digits)[0]
    a, e = total
    m, f = denom[0]
    high = _round(a * a, m * m, 2 * (e - f), digits, True)
    err = _bias(score, high, digits)
    reserve = eta - tail - Q(err[0], 10 ** (-err[1]))
    exact_range = interval(cost["chosen"], 4)[1]
    encoded = dict(
        score=_show(score),
        gain=show((score, high)),
        bias_upper=_show(err),
        range_runs=_runs((score[0] ** 2, 2 * score[1]), risk, reserve, digits),
    )
    r = dict(
        kind="normalized",
        significant_digits=places,
        multiplier_upper=_show(interval(cost["chosen"], 2)[1]),
        depth_upper=2 * max(sum(u["counts"]) for u in rows),
        range_runs=_runs(exact_range, risk, eta - tail, places),
        finite_divisors=encoded,
    )
    return dict(
        chosen=scales(cost["chosen"]),
        minimum=scales(cost["minimum"]),
        rows=checked,
        full_norm=show(denom),
        log_K=cost,
        budget=r,
        criterion=report["criterion"],
        exact_choice=report["exact_choice"],
        complete=report["complete"],
    )


def totals(budget, k):
    """Count state copies and bound walk calls without expanding huge integers."""
    if budget["kind"] == "menu":
        return

    def times(n, c):
        if n is None:
            return None
        # _runs writes either an integer or an integer mantissa times
        # 10^e with nonnegative e. No exponentiation is required.
        m, sep, e = n.partition("e+")
        return str(int(m) * c) + sep + e

    for policy in (budget, budget.get("finite_divisors")):
        if policy is not None:
            n = policy["range_runs"]
            policy["copies"] = times(n, k)
            policy["walk_calls_upper"] = times(n, k * budget["depth_upper"])
