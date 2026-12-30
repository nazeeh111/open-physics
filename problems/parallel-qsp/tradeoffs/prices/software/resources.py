"""Certified ranges and sufficient independent runs for Tr(rho^k R(rho)).

R is the squared modulus of the full amplitude divided by its squared
interval norm. The CLI replays a price certificate. The Python function
resources() takes the in-memory result of price_check.verify().
"""

import sys
from argparse import ArgumentParser
from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import lru_cache
from io import StringIO
from math import prod


def _need(ok, message):
    if not ok:
        raise ValueError(message)


def _rational(value):
    if type(value) in (int, Q):
        return Q(value)
    _need(
        type(value) is str and value and all(c in "0123456789+-./" for c in value),
        "use an integer, ordinary decimal or fraction",
    )
    return Q(value)


# A pair (m, e) denotes m times 10**e. Arithmetic never expands that power.
def _show(pair):
    m, e = pair
    if not m:
        return "0"
    s = str(m)
    k = len(s) - 1 + e
    if -4 <= k <= 18:
        if e >= 0:
            return s + "0" * e
        s = s.zfill(1 - e)
        return (s[:e] + "." + s[e:]).rstrip("0").rstrip(".")
    t = (s[0] + "." + s[1:]).rstrip("0").rstrip(".")
    return f"{t}e{k:+d}"


def _length(n):
    """Decimal length of a positive integer, including very long products."""
    k = ((n.bit_length() - 1) * 3) // 10
    p = 10 ** (k + 1)
    while n >= p:
        p *= 10
        k += 1
    return k + 1


def _round(a, b, e, digits, up):
    """Round (a/b) times 10**e to a positive digits-place mantissa."""
    k = _length(a) - _length(b)
    if a * 10 ** max(0, -k) < b * 10 ** max(0, k):
        k -= 1
    shift = digits - 1 - k
    a *= 10 ** max(0, shift)
    b *= 10 ** max(0, -shift)
    m = (a + b - 1) // b if up else a // b
    if m == 10**digits:
        return m // 10, e - shift + 1
    return m, e - shift


@lru_cache(maxsize=1024)
def _exp(n, b, digits):
    """Enclose exp(n / 2**b) without constructing its integer part."""
    if n == 0:
        one = 10 ** (digits - 1), 1 - digits
        return one, one
    s = max(0, abs(n).bit_length() - b)
    p = digits + (s + 2) // 3 + (digits + s + 1).bit_length() + 8
    unit = 10 ** (p - 1)
    den = 1 << (b + s)
    # For 0 < u = |n|/den < 1, each floor loses < 2 units in its term.
    term = total = unit
    j = 0
    while term:
        j += 1
        term = term * abs(n) // (j * den)
        total += term

    def endpoint(up):
        m, e = (total + 2 * j + 4 if up else total), 1 - p
        for _ in range(s):
            a = m * m
            big = a >= 10 * unit * unit
            d = 10 * unit if big else unit
            m = (a + d - 1) // d if up else a // d
            e = 2 * e + p - 1 + int(big)
            if m == 10 * unit:
                m, e = unit, e + 1
        if n < 0:
            return _round(1, m, -e, digits, not up)
        return _round(m, 1, e, digits, up)

    return endpoint(n < 0), endpoint(n > 0)


def _risk_log(delta, digits):
    """Upper bound on log(2/delta) using -log(1-z) for 0 <= z <= 1/2."""
    bits = 4 * digits + 24
    unit = 1 << bits

    def reduced(a, b):
        if a == b:
            return 0
        power, total = unit, 0
        for j in range(1, bits + 1):
            power = power * (a - b) // a
            total += power // j
        return total + 3 * bits + 1

    a, b = 2 * delta.denominator, delta.numerator
    e = a.bit_length() - b.bit_length()
    if a < b << e:
        e -= 1
    return Q(e * reduced(2, 1) + reduced(a, b << e), unit)


def _runs(square, log_risk, margin, digits):
    """A sufficient integer, compactly written as m followed by e zeros."""
    if margin <= 0:
        return None
    c = 2 * log_risk / margin**2
    m, e = square
    m, e = _round(m * c.numerator, c.denominator, e, digits, True)
    if e < 0:
        return "1" if -e >= digits else str(-(-m // 10 ** (-e)))
    return str(m) + ("0" * e if e <= 6 else f"e+{e}")


def _bias(lower, upper, digits):
    """An outward bound on 1 - lower/upper, even across a decade boundary."""
    m, e = lower
    n, f = upper
    _need((e, m) <= (f, n), "inconsistent compensation bounds")
    places = digits + 4
    shift = places + e - f
    safe = 0 if shift < 0 else m * 10**shift // n
    return (10**places - safe, -places)


def _data(report):
    # These are consistency checks. The CLI replays the actual proof.
    norms, cost = report["log_norms"], report["log_K"]
    b = norms["denominator_power"]
    _need(type(b) is int and b >= 0 and b == cost["denominator_power"], "log units")
    deg = report["degrees"]
    _need(
        len(deg) >= 2 and all(type(x) is int and x >= 0 for x in deg) and sum(deg),
        "slot degrees",
    )
    factors, full = norms["factors"], norms["product"]
    _need(len(factors) == len(deg), "one norm per slot")
    for lo, hi in [full, *factors]:
        _need(type(lo) is type(hi) is int and 0 <= hi - lo <= 2, "norm bounds")
    for name in ("chosen", "minimum"):
        lo, hi = cost[name]
        _need(type(lo) is type(hi) is int and 0 <= lo <= hi, "cost bounds")
    low = max(0, sum(t[0] for t in factors) - full[1])
    high = sum(t[1] for t in factors) - full[0]
    a, h = cost["chosen"]
    _need(low <= a <= h <= high, "inconsistent cost interval")
    _need(cost["minimum"][0] <= h, "minimum exceeds the chosen upper bound")
    return b, cost, factors, full, deg


def resources(report, eta="1/40", delta="1/20", tail=0, digits=18):
    """Use a genuine price_check.verify() result to budget the chosen rows.

    eta is total absolute error, delta the failure probability, and tail
    any separately justified error in the final mean. Numerical strings
    denote exact decimal endpoints or rational parameters. A run count
    such as 123e+456 means the integer 123 followed by 456 zeros.
    A null compiled run count means the bias bound exhausted the margin.
    The compiled plan specifies divisors and a score for ideal blocks.
    No gate synthesis is performed.
    """
    eta, delta, tail = map(_rational, (eta, delta, tail))
    _need(0 <= tail < eta, "require 0 <= tail < eta")
    _need(0 < delta < 1, "require 0 < delta < 1")
    _need(type(digits) is int and digits >= 1, "positive significant digits")
    b, cost, factors, full, deg = _data(report)

    def interval(bounds, power=1):
        a, h = bounds
        return _exp(power * a, b, digits)[0], _exp(power * h, b, digits)[1]

    def show(bounds):
        return list(map(_show, bounds))

    def costs(name):
        return {
            key: show(interval(cost[name], j)) for key, j in (("K", 1), ("K2", 2), ("K4", 4))
        }

    k, n = len(deg), sum(deg)
    balanced = (n + k - 1) // k
    slots = [interval(pair) for pair in factors]
    denominator = interval(full)
    # A lower gain works for both exact log uppers and their rounded-up
    # finite divisors. Use the latter to bound the largest possible gain.
    h = sum(pair[1] for pair in factors)
    score = _exp(2 * max(0, h - full[1]), b, digits)[0]
    divisors = [pair[1] for pair in slots]
    m, e = denominator[0]
    gain_high = _round(
        prod(x for x, _ in divisors) ** 2,
        m * m,
        2 * (sum(y for _, y in divisors) - e),
        digits,
        True,
    )
    bias = _bias(score, gain_high, digits)
    reserve = eta - tail - Q(bias[0], 10 ** (-bias[1]))
    square = score[0] ** 2, 2 * score[1]
    risk = _risk_log(delta, digits)
    ideal = interval(cost["chosen"], 4)[1]
    return {
        "complete": report["complete"],
        "exact_choice": report["exact_choice"],
        "slots": k,
        "degrees": deg[:],
        "response_degree": 2 * n,
        "balanced_cap": balanced,
        "theorem_3_2_degree_case": k <= 2 * n and max(deg) <= balanced,
        "query_depth_upper": 2 * max(deg),
        "eta": str(eta),
        "delta": str(delta),
        "tail": str(tail),
        "digits": digits,
        "chosen": costs("chosen"),
        "minimum": costs("minimum"),
        "product_norm": show(denominator),
        "factor_norms": [show(pair) for pair in slots],
        "exact_norm_runs": _runs(ideal, risk, eta - tail, digits),
        "compiled": {
            "divisors": list(map(_show, divisors)),
            "gain": show((score, gain_high)),
            "score": _show(score),
            "bias_upper": _show(bias),
            "runs": _runs(square, risk, reserve, digits),
        },
    }


def present(r):
    source = r.get("input_source", "verifier report")
    print(f"Normalized trace Tr(rho^{r['slots']} R(rho)), {source}")
    print(f"Complete {r['complete']}, exact choice {r['exact_choice']}")
    print(f"Slot degrees {r['degrees']}, ideal query depth <= {r['query_depth_upper']}")
    if not r["theorem_3_2_degree_case"]:
        print("Using the direct cyclic test beyond Theorem 3.2's degree or thread range.")
    a, b = r["product_norm"]
    print(f"Full amplitude norm in [{a}, {b}]")
    for name in ("chosen", "minimum"):
        for key, (a, b) in r[name].items():
            label = {"K": "K", "K2": "K^2", "K4": "K^4"}[key]
            print(f"{name} {label} in [{a}, {b}]")
    print(f"Absolute error {r['eta']}, risk {r['delta']}, external allowance {r['tail']}")
    print(f"With exact norms and compensation, {r['exact_norm_runs']} runs suffice.")
    c = r["compiled"]
    print("Safe factor divisors " + ", ".join(c["divisors"]))
    print(f"Compensating gain in [{c['gain'][0]}, {c['gain'][1]}]")
    print(f"Score +/-{c['score']} by the cyclic sign on success and 0 on failure.")
    print(f"Compensation bias <= {c['bias_upper']}.")
    if c["runs"] is None:
        print("No remaining error margin. Increase digits or refine the norm bounds.")
    else:
        print(f"With these divisors and score, {c['runs']} runs suffice.")
    print("Each independent run uses fresh slot inputs and assumes ideal block encodings.")


def main(argv=None):
    import price_check

    if hasattr(price_check, "cli_limits"):
        price_check.cli_limits()

    p = ArgumentParser(description=__doc__)
    p.add_argument("input_or_proof", help="input file, or proof file with --embedded")
    p.add_argument("proof", nargs="?", help="certificate for the separate input")
    p.add_argument("--embedded", action="store_true", help="bind only to the proof's own input")
    p.add_argument("--complete", action="store_true", help="require a completed proof")
    p.add_argument("--bits", type=int, help="reject lower proof precisions")
    p.add_argument("--exact", action="store_true", help="require a proved optimal choice")
    p.add_argument(
        "--eta", "--epsilon", default="1/40", help="total additive error (default 1/40)"
    )
    p.add_argument("--delta", default="1/20", help="failure probability (default 1/20)")
    p.add_argument("--tail", default="0", help="external deterministic error allowance")
    p.add_argument("--digits", type=int, default=18, help="significant digits (default 18)")
    p.add_argument("--json", action="store_true", help="machine-readable report")
    a = p.parse_args(argv)
    if a.embedded != (a.proof is None):
        p.error("give INPUT PROOF or --embedded PROOF")
    try:
        proof = price_check.read(a.input_or_proof if a.embedded else a.proof)
        problem = proof["input"] if a.embedded else price_check.read(a.input_or_proof)
        report = price_check.verify(
            problem, proof, complete=a.complete, exact=a.exact, bits=a.bits
        )
        digits = sys.get_int_max_str_digits()
        if digits and (2 * sum(report["degrees"]) >= 10**digits or a.digits + 4 > digits):
            p.error(
                "derived degree or precision exceeds integer limit, try "
                "python3 -X int_max_str_digits=32768 for trusted input"
            )
        r = resources(report, a.eta, a.delta, a.tail, a.digits)
        r["input_source"] = "embedded input only" if a.embedded else "separate input checked"
        data = price_check.encoded(r).decode("utf-8")
        if not a.json:
            stream = StringIO()
            with redirect_stdout(stream):
                present(r)
            data = stream.getvalue()
    except (KeyError, TypeError, ValueError, ZeroDivisionError, OSError, RecursionError) as exc:
        p.error(str(exc))
    print(data, end="")
    return 2 if r["compiled"]["runs"] is None else 0


if __name__ == "__main__":
    raise SystemExit(main())
