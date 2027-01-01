"""Independent certificate check for balance.py.

Validate factor counts and the sharp scalar bound. Verify every monic norm
on a complete partition of [-1,1], including at real roots. A valid report
certifies the cost of the displayed allocation. It need not be optimal.
"""

from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import argparse
import json


def check(ok, message):
    if not ok:
        raise ValueError(message)


def integer(x):
    return type(x) is int


def number(x):
    if integer(x):
        return Fraction(x)
    check(type(x) is str and x.isascii(), "bad rational")
    fields = x.split("/")
    check(len(fields) in (1, 2), "bad rational")
    digits = fields[0]
    if digits.startswith("-"):
        digits = digits[1:]
    check(digits.isdigit() and (digits == "0" or not digits.startswith("0")), "digits")
    if len(fields) == 2:
        check(fields[1].isdigit() and fields[1][0] != "0", "denominator")
    return Fraction(x)


def load(path):
    def unique(pairs):
        result = dict(pairs)
        check(len(result) == len(pairs), "duplicate key")
        return result

    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


@lru_cache(maxsize=32768)
def mantissa(p, q, bits):
    """Enclose log(p/q) with direct integer powers, q <= p <= 2q."""
    check(q <= p <= 2 * q, "mantissa range")
    top, base = p - q, p + q
    a, b = top, base
    steps = 2 + bits // 3
    total = 0
    for j in range(steps):
        total += (a << (bits + 1)) // (b * (2 * j + 1))
        a *= top * top
        b *= base * base
    # Rounding costs one unit per term. The remaining geometric tail
    # is below one unit since |(p-q)/(p+q)| <= 1/3.
    return total, total + steps + 1


@lru_cache(maxsize=32768)
def logs(v, bits):
    check(v > 0, "zero witness")
    if v < 1:
        lo, hi = logs(1 / v, bits)
        return -hi, -lo
    p, q = v.numerator, v.denominator
    t = (p // q).bit_length() - 1
    low, high = mantissa(p, q << t, bits)
    l2, h2 = mantissa(2, 1, bits)
    return low + t * l2, high + t * h2


def interval(value):
    check(
        type(value) is list and len(value) == 2 and all(integer(v) for v in value),
        "integer interval required",
    )
    a, b = value
    check(a <= b, "reversed interval")
    return a, b


def one_norm(record, roots, row, bits):
    check(
        type(record) is dict and set(record) == {"at", "depths", "bounds"},
        "norm fields",
    )
    low, high = interval(record["bounds"])
    check(high - low <= 4, "loose norm")
    position = number(record["at"])
    check(-1 <= position <= 1, "witness outside the interval")
    scale = bits + sum(row).bit_length() + 64
    divisor = 2 ** (scale + 1 - bits)
    factors = [(x, y, n) for (x, y, _), n in zip(roots, row) if n]
    observed = sum(n * logs((position - x) ** 2 + y, scale)[0] for x, y, n in factors)
    check(observed >= low * divisor, "invalid lower bound")
    check(type(record["depths"]) is list, "missing interval cover")
    start = Fraction(-1)
    for step in record["depths"]:
        check(integer(step) and 0 <= step <= len(record["depths"]), "invalid depth")
        end = start + Fraction(2, 2**step)
        check(end <= 1, "cover overrun")
        center = (start + end) / 2
        upper = 0
        left, right = Fraction(), Fraction()
        for x, y, n in factors:
            ref = (center - x) ** 2 + y
            if ref == 0:
                ref = (end - x) ** 2
            upper += n * logs(ref, scale)[1]
            left += n * (((start - x) ** 2 + y) / ref - 1)
            right += n * (((end - x) ** 2 + y) / ref - 1)
        # For v>0, log(D/v) <= D/v-1. The sum of these quadratics
        # is convex. Take its larger value at the two endpoints.
        check(
            upper + max(left, right) * 2**scale <= high * divisor,
            "invalid continuous upper bound",
        )
        start = end
    check(start == 1, "incomplete cover")
    return low, high


def scalar(roots, allocation, k, q):
    n = k * q
    w = []
    near = []
    for i, (a, b, m) in enumerate(roots):
        r2 = a * a + b
        if r2 <= 144:
            w.append(Fraction())
            near.append(i)
        else:
            w.append(-a / (r2 + abs(a)))
    mean = sum(m * t for t, (_, _, m) in zip(w, roots)) / n
    deviations = [t - mean for t in w]
    squares = sum(m * v * v for v, (_, _, m) in zip(deviations, roots))
    objective = sum(abs(sum(v * m for v, m in zip(deviations, g))) for g in allocation)
    coeff2 = max(
        Fraction(4 * a * n * (k - a) ** 2, k**3 * (n - a)) for a in range(1, k // 2 + 1)
    )
    check(objective**2 <= k * coeff2 * squares, "scalar discrepancy")
    if sum(roots[i][2] for i in near) <= k:
        check(all(sum(row[i] for i in near) <= 2 for row in allocation), "near count")


def verify(data, cert):
    check(type(data) is dict and set(data) == {"k", "roots"}, "instance")
    k = data["k"]
    check(integer(k) and k >= 2 and type(data["roots"]) is list, "width or roots")
    roots = []
    for z in data["roots"]:
        check(type(z) is list and len(z) == 3, "root triple")
        a, b, count = number(z[0]), number(z[1]), z[2]
        check(b >= 0 and integer(count) and count > 0, "bad root")
        roots.append((a, b, count))
    total = [m for _, _, m in roots]
    q, rem = divmod(sum(total), k)
    check(q > 0 and rem == 0, "degree not divisible by k")
    keys = {"k", "q", "allocation", "norms", "norm_indices", "log_bits", "log_cost"}
    check(type(cert) is dict and set(cert) == keys, "certificate fields")
    bits = cert["log_bits"]
    check(integer(bits) and bits == 52 + k.bit_length(), "precision")
    check(integer(cert["k"]) and cert["k"] == k, "k")
    check(integer(cert["q"]) and cert["q"] == q, "q")
    allocation = cert["allocation"]
    check(type(allocation) is list and len(allocation) == k, "allocation")
    for row in allocation:
        check(type(row) is list and len(row) == len(roots), "group length")
        check(all(integer(x) and x >= 0 for x in row) and sum(row) == q, "group counts")
    check(list(map(sum, zip(*allocation))) == total, "product identity")
    scalar(roots, allocation, k, q)
    refs, norms = cert["norm_indices"], cert["norms"]
    check(type(norms) is list and type(refs) is list and len(refs) == k + 1, "norm list")
    check(all(integer(i) and 0 <= i < len(norms) for i in refs), "norm index")
    check(set(refs) == set(range(len(norms))), "unused norm")
    known = {}
    bounds = []
    for j, row in zip(refs, [total, *allocation]):
        if j not in known:
            known[j] = row, one_norm(norms[j], roots, row, bits)
        check(known[j][0] == row, "reused different factor")
        bounds.append(known[j][1])
    lo, hi = interval(cert["log_cost"])
    check(lo == max(0, sum(a for a, b in bounds[1:]) - bounds[0][1]), "lower cost")
    check(hi == sum(b for a, b in bounds[1:]) - bounds[0][0], "upper cost")
    check((hi - lo) * 2**48 <= 2**bits, "insufficient accuracy")
    return lo, hi, bits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        low, high, bits = verify(load(args.input), load(args.certificate))
        print(f"Verified counts, scalar bound and norms. {low} <= 2^{bits} log K <= {high}.")
    except (TypeError, ValueError, OSError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
