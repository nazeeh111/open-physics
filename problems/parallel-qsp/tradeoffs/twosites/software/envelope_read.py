"""Verify a sharp worst-cost certificate for two root locations.

All comparison operations use integer arithmetic. Binary numbers here
are pairs [m,e] with value m * 2**e. Huge exponents need no huge mantissa.
"""
from argparse import ArgumentParser
from functools import cmp_to_key
import json
from pathlib import Path
import sys


def need(test, message):
    if not test:
        raise ValueError(message)


def problem(n, k, q, bits):
    need(all(type(i) is int and 0 < i.bit_length() <= 256 for i in (n, k, q)),
         "use positive integers of at most 256 bits")
    need(k >= 2 and 1 <= q < n <= k * q, "need k >= 2 and q < n <= kq")
    need(type(bits) is int and 1 <= bits <= 256, "precision must be in 1..256")
    b = ((n + q - 1) // q) // 2
    precision = bits + 3 * n.bit_length() + 20
    return b, precision, 2 * precision + 2 * n.bit_length() + 20


def compare(x, y):
    """Sign of x-y with work independent of exponent size in unary."""
    a, e = x
    b, f = y
    if not a or not b:
        return (a > b) - (a < b)
    d = (a.bit_length() + e) - (b.bit_length() + f)
    if d:
        return 1 if d > 0 else -1
    a, b = a << max(0, e - f), b << max(0, f - e)
    return (a > b) - (a < b)


def shift(value, places, up):
    return -(-value >> places) if up else (value >> places)


def product(x, y, w, up):
    a, e = x
    b, f = y
    h = a * b
    d = max(0, h.bit_length() - w)
    return shift(h, d, up), e + f + d


def power(x, exponent, w, up):
    result = (1, 0)
    while exponent:
        if exponent & 1:
            result = product(result, x, w, up)
        exponent >>= 1
        if exponent:
            x = product(x, x, w, up)
    return result


def fixed(x, exponent, w, up):
    """Round (x / 2**w)**exponent outward with w fractional bits."""
    result = 1 << w
    while exponent:
        if exponent & 1:
            result = shift(result * x, w, up)
        exponent >>= 1
        if exponent:
            x = shift(x * x, w, up)
    return result


def directed_sign(r, s, a, p, w, up):
    """Compare left and right sides, rounding left up iff up is true."""
    n = r + s
    d = 1 << w
    z = a << (w - p)
    fr = fixed(z, r, w, up)
    fs = fixed(z, s, w, up)
    fn = fixed(z, n, w, up)
    left = product(power((n, 0), n, w, up), power((a, -p), r * s, w, up), w, up)
    left = product(left, power((d + fr, -w), r, w, up), w, up)
    left = product(left, power((d + fs, -w), s, w, up), w, up)
    right = product(power((r, 0), r, w, not up), power((s, 0), s, w, not up), w, not up)
    right = product(right, power((d - fn, -w), n, w, not up), w, not up)
    return compare(left, right)


def cost_interval(n, q, m, pair, p, w):
    need(type(pair) is list and len(pair) == 2 and all(type(t) is int for t in pair),
         "expected two scaled integers per root bracket")
    lo, hi = pair
    need(0 < lo < hi < (1 << p) and hi - lo <= 4, "bad root bracket")
    need(directed_sign(m, n-m, lo, p, w, True) < 0, "lower root bound failed")
    need(directed_sign(m, n-m, hi, p, w, False) > 0, "upper root bound failed")
    e = m * (n - m * q)
    numerator = 1 << (p + w)
    lower = power((numerator // hi, -w), e, w, False)
    upper = power((-(-numerator // lo), -w), e, w, True)
    return lower, upper


def neighborhood(b, j, l):
    need(type(j) is int and type(l) is int and 1 <= j <= l <= b and l-j <= 1,
         "expected one index or two adjacent indices")
    return range(max(1, j-1), min(b, l+1)+1)


def display(number, bits, up):
    m, e = number
    d = max(0, m.bit_length() - bits - 5)
    return [shift(m, d, up), e + d]


def verify(n, k, q, bits, proof):
    b, p, w = problem(n, k, q, bits)
    request = [n, k, q, bits]
    need(type(proof) is dict and set(proof) == {"request", "first", "last", "brackets"},
         "bad certificate fields")
    need(proof["request"] == request and all(type(t) is int for t in proof["request"]),
         "certificate belongs to a different request")
    j, l = proof["first"], proof["last"]
    rows = neighborhood(b, j, l)
    pairs = proof["brackets"]
    need(type(pairs) is list and len(pairs) == len(rows), "wrong number of brackets")
    costs = {m: cost_interval(n, q, m, r, p, w)
             for m, r in zip(rows, pairs, strict=True)}
    if j > 1:
        need(compare(costs[j-1][1], costs[j][0]) < 0, "left neighbor not excluded")
    if l < b:
        need(compare(costs[l+1][1], costs[l][0]) < 0, "right neighbor not excluded")
    # Strict concavity excludes all indices below j and above l.
    lower = display(max((costs[j][0], costs[l][0]), key=cmp_to_key(compare)), bits, False)
    upper = display(max((costs[j][1], costs[l][1]), key=cmp_to_key(compare)), bits, True)
    need(0 < lower[0] and compare(lower, upper) <= 0, "invalid cost interval")
    need(compare((lower[0] * ((1 << bits) + 1), lower[1]), (upper[0], upper[1] + bits)) >= 0,
         "claimed relative width not reached")
    possible = [j] if j == l else [j, l]
    if j != l:
        if compare(costs[j][1], costs[l][0]) < 0:
            possible = [l]
        elif compare(costs[l][1], costs[j][0]) < 0:
            possible = [j]
    return dict(minority_candidates=possible, cap=q, slots=k, degree=n,
                root_denominator_power=p, relative_bits=bits,
                amplitude_cost_lower=lower, amplitude_cost_upper=upper)


def fields(pairs):
    d = dict(pairs)
    need(len(d) == len(pairs), "duplicate key")
    return d


def reject(_):
    raise ValueError("only integer JSON numbers are allowed")


def read(path):
    raw = Path(path).read_bytes()
    need(len(raw) <= 32768, "certificate exceeds 32 KiB")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=fields,
                      parse_constant=reject, parse_float=reject)


def parser(description):
    p = ArgumentParser(description=description)
    p.add_argument("n", type=int, help="amplitude degree")
    p.add_argument("k", type=int, help="available slots")
    p.add_argument("q", type=int, help="degree cap per slot")
    p.add_argument("--bits", type=int, default=48, help="relative accuracy in bits")
    return p


def main():
    p = parser(__doc__)
    p.add_argument("proof", help="certificate JSON")
    args = p.parse_args()
    result = verify(args.n, args.k, args.q, args.bits, read(args.proof))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as error:
        sys.exit(str(error))
