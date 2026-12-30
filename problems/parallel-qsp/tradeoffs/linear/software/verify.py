"""Independent verifier for the worst cost and rational Chebyshev response.

Use Python 3.12. All verification decisions are exact integer or rational
computations. No generator, floating-point root library, or plotting code
is imported. The optional --width and --error bind the input parameters.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from json import loads
from math import gcd, isqrt
from pathlib import Path
from re import fullmatch


def require(ok, why):
    if not ok:
        raise ValueError(why)


def integer(n, low, high, why):
    require(type(n) is int and low <= n <= high, why)
    return n


def array(values, count, why):
    require(type(values) is list and len(values) == count, why)
    return values


def rational(pair):
    a, b = array(pair, 2, "rational pair expected")
    bound = (1 << 1600) - 1
    integer(b, 1, bound, "denominator")
    integer(a, 0, b, "numerator")
    require(gcd(a, b) == 1, "fraction must be reduced")
    return F(a, b)


def read(path):
    def unique(items):
        obj = {}
        for name, value in items:
            require(name not in obj, "duplicate JSON key")
            obj[name] = value
        return obj

    def reject(_):
        raise ValueError("only exact integers are permitted")

    def small(s):
        require(len(s) <= 800, "integer token too long")
        return int(s)

    limit = 512 * 1024
    with Path(path).open("rb") as f:
        raw = f.read(limit + 1)
    require(len(raw) <= limit, "oversized input")
    return loads(
        raw.decode("ascii"),
        parse_int=small,
        parse_float=reject,
        parse_constant=reject,
        object_pairs_hook=unique,
    )


def T(k, x, unit):
    """Integer homogenization of the three-term recurrence for T_k."""
    a, b = 1, x
    square = unit * unit
    for _ in range(1, k):
        a, b = b, 2 * x * b - square * a
    return b


def root_cost(doc, k, delta):
    bits = integer(doc["bits"], 64, 2000, "root precision")
    unit = 1 << bits
    left = integer(doc["u"], 0, unit, "scalar")
    right = min(left + 1, unit)
    c = 1 - 2 * delta

    def compare(j):
        d = j ** (2 * k)
        e = unit ** (2 * k)
        return 2 * d * e * c.denominator - (d * d + e * e) * c.numerator

    require(compare(left) <= 0 <= compare(right), "scalar bracket")
    low = high = 1
    prev = 0
    for r in array(doc["cosine"], k // 2, "wrong root count"):
        integer(r, prev + 1, unit - 2, "unordered root cells")
        require(T(k, r, unit) * T(k, r + 1, unit) < 0, "wrong cosine bracket")
        prev = r + 1
        for _ in range(2):
            low *= unit * unit + left * left + 2 * r * left
            high *= unit * unit + right * right + 2 * (r + 1) * right
    if k % 2:
        require(T(k, 0, unit) == 0, "central root")
        low *= unit * unit + left * left
        high *= unit * unit + right * right
    a, b = array(doc["gain64"], 2, "two gain endpoints")
    integer(a, 1, 1 << (4 * k + 70), "lower endpoint")
    integer(b, a, a + 2, "upper endpoint")
    scale = 1 << 64
    require(
        a * 2 * (unit ** (4 * k) + right ** (4 * k)) <= scale * low * low, "false lower bound"
    )
    require(
        b * 2 * (unit ** (4 * k) + left ** (4 * k)) >= scale * high * high, "false upper bound"
    )
    return F(a, scale), F(b, scale), unit


def laurent(filt, k, delta, lower, unit):
    """Certify all endpoints, normalization and additive error of the supplied filter."""
    require(type(filt) is dict and set(filt) == {"rows", "gain"}, "filter fields")
    gain = integer(filt["gain"], 1, unit << (4 * k + 4), "gain")
    require(gain * (1 << 40) <= unit * lower * ((1 << 40) + 1), "gain gap")
    seq = [gain]
    cost_num = gain
    row_den = unit * unit
    for row in array(filt["rows"], k, "filter row count"):
        a, b, h = [
            integer(v, -unit, unit, "slot coefficient") for v in array(row, 3, "slot format")
        ]
        peak = max((a + b) ** 2, (b - a) ** 2) + h * h
        require(0 < peak <= row_den, "continuous slot norm")
        cost_num *= peak
        result = [0] * (len(seq) + 4)
        square = [a * a, 4 * a * b, 2 * a * a + 4 * b * b + 4 * h * h, 4 * a * b, a * a]
        for i, m in enumerate(seq):
            for j, r in enumerate(square):
                result[i + j] += m * r
        seq = result
    den = unit * (4 * row_den) ** k
    require(len(seq) == 4 * k + 1 and seq == seq[::-1], "Laurent shape")
    seq[0] -= den // 4
    seq[-1] -= den // 4
    seq[2 * k] -= den // 2
    error = sum(map(abs, seq))
    require(error * delta.denominator <= delta.numerator * den, "uniform error bound")
    cost_den = unit * row_den**k
    require(cost_num >= cost_den * lower, "cost lower bound conflict")
    return F(gain, unit), F(error, den), F(cost_num, cost_den)


def check(doc, width=None, error=None):
    require(type(doc) is dict, "record object")
    basic = {"scheme", "width", "error"}
    require(basic <= set(doc) and doc["scheme"] == "interval-linear-v1", "scheme")
    k = integer(doc["width"], 2, 64, "width")
    d = rational(doc["error"])
    if width is not None:
        require(type(width) is int and k == width, "unexpected width")
    if error is not None:
        require(type(error) in (int, F) and d == error, "unexpected error")
    result = {"width": k, "error": d}
    if d >= F(1, 2):
        require(set(doc) == basic | {"constant"}, "constant record fields")
        gain = rational(doc["constant"])
        require(gain == 1 - d, "incorrect constant")
        result.update(model="constant", cost2=(gain, gain), gain=gain, error_bound=d)
    else:
        extra = {"filter"} if d else set()
        require(
            set(doc) == basic | {"bits", "u", "cosine", "gain64"} | extra, "root record fields"
        )
        lo, hi, unit = root_cost(doc, k, d)
        result.update(model="algebraic", cost2=(lo, hi))
        if d:
            gain, bound, implemented = laurent(doc["filter"], k, d, lo, unit)
            result.update(
                model="rational", gain=gain, error_bound=bound, implemented2=implemented
            )
    return result


def sqrt_interval(bounds, places=12):
    scale = 10**places
    a, b = bounds
    lo = isqrt(a.numerator * scale * scale // a.denominator)
    hi = isqrt(b.numerator * scale * scale // b.denominator)
    if hi * hi * b.denominator < b.numerator * scale * scale:
        hi += 1
    return lo, hi


def fmt(value, places):
    scale = 10**places
    return f"{value // scale}.{value % scale:0{places}d}"


def show(report):
    print("Width", report["width"], "error", report["error"], "implementation", report["model"])
    for name, bounds in [("Worst K", report["cost2"])]:
        a, b = sqrt_interval(bounds)
        print(name, f"[{fmt(a, 12)}, {fmt(b, 12)}]")
    if report["model"] == "rational":
        a, b = sqrt_interval([report["implemented2"]] * 2)
        print("Implemented K", f"[{fmt(a, 12)}, {fmt(b, 12)}]")
        limit = report["error_bound"]
        up = -((-limit.numerator * 10**16) // limit.denominator)
        print("Laurent error upper, rounded up", fmt(up, 16))
        print("Continuous norms and required tolerance checked exactly.")
    if report["model"] == "algebraic":
        print("Use the exact Chebyshev roots. No rounded zero-error implementation is claimed.")


def request(s):
    require(
        len(s) <= 1024 and fullmatch(r"(?:[0-9]+(?:\.[0-9]+)?|[0-9]+/[0-9]+)", s),
        "error syntax",
    )
    d = F(s)
    require(0 <= d <= 1 and d.denominator.bit_length() <= 1600, "error range")
    return d


def main():
    cli = ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("certificate", type=Path)
    cli.add_argument("--width", type=int)
    cli.add_argument("--error")
    ns = cli.parse_args()
    try:
        error = request(ns.error) if ns.error is not None else None
        show(check(read(ns.certificate), ns.width, error))
    except (ArithmeticError, OSError, ValueError, RecursionError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
