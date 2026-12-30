"""Generate a certificate for a two-arm spectral filter experiment.

Use beta_check.py for independent verification. All powers, signs, scales
and bounds below are evaluated with integers or exact rational numbers.
"""

import re
from argparse import ArgumentParser
from fractions import Fraction as Q
from json import dumps
from pathlib import Path


def need(ok, message):
    if not ok:
        raise ValueError(message)


def unit(text):
    """CLI probabilities are positive decimals or fractions less than one."""
    need(
        isinstance(text, str)
        and len(text) <= 24
        and re.fullmatch(r"(?:0?\.[0-9]+|[1-9][0-9]*/[1-9][0-9]*)", text),
        "use a fraction such as 1/100 or a decimal such as 0.01",
    )
    return Q(text)


def fraction(x):
    return [x.numerator, x.denominator]


def level(k, q, eta, delta):
    need(type(k) is int and 2 <= k <= 32 and k % 2 == 0, "k must be even, 2 to 32")
    need(type(q) is int and 2 <= q <= 128 and k * q <= 512, "need 2 <= q <= 128 and k*q <= 512")
    for x in (eta, delta):
        need(
            type(x) is Q and 0 < x < 1 and x.denominator < 2**32,
            "need reduced probabilities in (0,1) with denominators below 2^32",
        )


def ceiling(x):
    return -(-x.numerator // x.denominator)


def log_bracket(delta, bits):
    """Bound log(2/delta) using the positive series for 2 atanh(z)."""
    z = 2 / delta
    h = z.numerator.bit_length() - z.denominator.bit_length()
    if z < 1 << h:
        h -= 1
    u = z / (1 << h)
    need(1 <= u < 2, "log normalization")
    for attempt in range(5):
        steps = (bits + 52) // 3 + 16 * attempt
        # Keep only the integer part of each scaled summand. At z<=1/3
        # the omitted tail after s terms is at most 9^(-s).
        guard = bits + 50 + 48 * attempt
        s = 1 << guard
        low = high = 0
        for v, c in ((Q(1, 3), h), ((u - 1) / (u + 1), 1)):
            a, b = fraction(v)
            p, t = a * (2 * s), b
            subtotal = 0
            for j in range(1, 2 * steps, 2):
                subtotal += p // (t * j)
                p *= a * a
                t *= b * b
            low += c * subtotal
            high += c * (subtotal + steps + ceiling(Q(s, 9**steps)))
        d = 1 << (guard - bits)
        if low // d == high // d:
            return low // d
    raise ValueError("could not resolve the log floor")


def arm(degree, neg, pos):
    """Squared value x^degree (1-x)^neg (1+x)^pos, before normalization."""
    return degree, neg, pos


def variants(k, q):
    p = Q(q - 1, q) ** (q - 1) / q
    a = Q(q - 2, q) ** (q - 2) * Q(2, q) ** 2
    return p, (
        ("separate", (arm(2 * q - 2, 2, 0), arm(2 * q - 2, 0, 2)), (Q(4), Q(4))),
        ("paired", (arm(2 * q, 0, 0), arm(2 * q - 4, 2, 2)), (Q(1), a)),
    )


def derivative(plan, dust, x, d):
    """Sign of the derivative at x/d, after clearing positive factors."""
    if dust:
        return 5 * d**5 - 16 * d * d * x**3 + 10 * x**5
    pair = []
    for i, j, h in plan:

        def atom(u, i=i, j=j, h=h):
            f = u ** (i + 1) * (d - u) ** j * (d + u) ** h
            fp = (i + 1) * (f // u) - j * (f // (d - u)) + h * (f // (d + u))
            return f, fp

        v, dv = atom(x)
        w, dw = atom(d - x)
        pair.append((v + w, dv - dw))
    (a, b), (u, v) = pair
    return a * v + b * u


def peak_cell(plan, dust, bits):
    """Find the cell containing the maximum. The verifier proves uniqueness."""
    x, d = 1, 2
    for _ in range(bits - 1):
        x *= 2
        d *= 2
        if derivative(plan, dust, x + 1, d) > 0:
            x += 1
    return x


def peak_bounds(plan, dust, x, bits):
    """Integer bounds on the scalar peak with a shared power-of-two denominator."""
    d = 1 << bits
    if dust:
        lower = x**5 * (d**5 - 2 * x**3 * d * d + x**5)
        upper = (x + 1) ** 5 * (d**5 - 2 * x**3 * d * d + (x + 1) ** 5)
        return lower, upper, 10 * bits
    lower = upper = 1
    shift = 0
    for i, j, h in plan:

        def atom(lo, hi, i=i, j=j, h=h):
            return hi ** (i + 1) * (d - lo) ** j * (d + hi) ** h

        lower *= atom(x, x) + atom(d - x, d - x)
        upper *= atom(x, x + 1) + atom(d - x - 1, d - x)
        shift += bits * (1 + i + j + h)
    return lower, upper, shift


def exact_rounds(lo, hi, loglo, loghi, eta):
    a = ceiling(2 * lo * loglo / eta**2)
    b = ceiling(2 * hi * loghi / eta**2)
    return a if a == b else None


def proposal(k, q, eta, delta, bits):
    p, choices = variants(k, q)
    half = k // 2
    # The larger scale also bounds both raw second moments.
    max_range = (4 / p) ** (2 * k)
    log_bits = bits + max_range.numerator.bit_length() - max_range.denominator.bit_length() + 16
    log_int = log_bracket(delta, log_bits)
    log_lo, log_hi = Q(log_int, 1 << log_bits), Q(log_int + 1, 1 << log_bits)
    mixed = (Q(3, 4**q) / p) ** k
    floor = Q(q - 1, q) ** half
    result = {
        "format": "beta-filter-1",
        "request": {"k": k, "q": q, "eta": fraction(eta), "delta": fraction(delta)},
        "p": fraction(p),
        "log": {"bits": log_bits, "floor": log_int},
        "moment_bits": bits,
        "controls": {
            "pure_trace": 0,
            "mixed_trace": fraction(mixed / 2 ** (k - 1)),
            "peak_trace": [fraction(floor), fraction(floor + mixed / 2**k)],
        },
        "plans": {},
    }
    for name, plan, norms in choices:
        A = (norms[0] * norms[1]) ** half / p**k
        range_count = exact_rounds(A * A, A * A, log_lo, log_hi, eta)
        if range_count is None:
            return None
        scale = A / p**k
        # Enough room for a local upper bound obtained term by term.
        xbits = (
            bits
            + max(0, scale.numerator.bit_length() - scale.denominator.bit_length())
            + 3 * k
            + 16
        )
        dust = q == 2 and name == "paired"
        for _ in range(5):
            need(xbits <= 1024, "cell precision limit")
            x = peak_cell(plan, dust, xbits)
            bl, bu, shift = peak_bounds(plan, dust, x, xbits)
            need(0 < bl <= bu, "positive bracket")
            numer = scale.numerator << bits
            denom = scale.denominator << (shift * half)
            low = (numer * bl**half) // denom
            high = -((-numer * bu**half) // denom)
            if high - low <= 2:
                break
            xbits += 32
        else:
            raise ValueError("peak enclosure too wide")
        vlo, vhi = Q(low, 1 << bits), Q(high, 1 << bits)
        count = exact_rounds(vlo, vhi, log_lo, log_hi, eta)
        if count is None:
            return None
        result["plans"][name] = {
            "rows": [
                {"copies": half, "powers": [v // 2 for v in row], "norm2": fraction(norm)}
                for row, norm in zip(plan, norms)
            ],
            "A": fraction(A),
            "peak": {"model": "dust" if dust else "binary", "left": x, "bits": xbits},
            "V": [low, high],
            "range_rounds": range_count,
            "raw_rounds": count,
            "pure_second": 0,
            "mixed_second": fraction(A * mixed),
            "peak_second_lower": fraction(A * floor),
        }
    return result


def generate(k=4, q=16, eta=Q(1, 100), delta=Q(1, 20)):
    level(k, q, eta, delta)
    for bits in (96, 160, 224, 288):
        output = proposal(k, q, eta, delta, bits)
        if output is not None:
            return output
    raise ValueError("precision limit reached before the round counts agreed")


def serialize(result):
    return dumps(result, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"


def save(path, result):
    data = serialize(result)
    with Path(path).open("x", encoding="utf-8", newline="\n") as output:
        output.write(data)


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("output", type=Path, help="new certificate file")
    parser.add_argument("--k", type=int, default=4)
    parser.add_argument("--q", type=int, default=16)
    parser.add_argument("--eta", default="1/100", help="absolute error, default 1/100")
    parser.add_argument("--delta", default="1/20", help="failure probability, default 1/20")
    args = parser.parse_args()
    try:
        record = generate(args.k, args.q, unit(args.eta), unit(args.delta))
        save(args.output, record)
    except (ValueError, OSError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(f"Wrote {args.output}. Run beta_check.py on this file before using the counts.")


if __name__ == "__main__":
    main()
