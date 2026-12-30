"""Check beta-filter-1 records from scratch, without loading a producer.

The arithmetic uses exact integers and rational numbers. Every peak proof
covers the full continuous domain, including the exceptional q=2 limit.
"""

import csv
import json
import re
import sys
from argparse import ArgumentParser
from fractions import Fraction as F
from io import StringIO
from math import comb, gcd, prod
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def object_with_unique_keys(pairs):
    value = dict(pairs)
    require(len(value) == len(pairs), "duplicate JSON key")
    return value


def forbid(value):
    raise ValueError("only integer JSON numbers are allowed")


def parse_integer(text):
    require(len(text) <= 3200, "integer token too long")
    return int(text)


def decode(raw):
    require(
        type(raw) is bytes and len(raw) <= 128 * 1024, "expected at most 128 KiB of UTF-8 JSON"
    )
    return json.loads(
        raw.decode("utf-8"),
        object_pairs_hook=object_with_unique_keys,
        parse_int=parse_integer,
        parse_float=forbid,
        parse_constant=forbid,
    )


def read(path):
    with Path(path).open("rb") as stream:
        return decode(stream.read(128 * 1024 + 1))


def fields(value, names):
    require(
        type(value) is dict and set(value) == set(names.split()), "expected fields " + names
    )


def integer(value, lo, hi):
    require(type(value) is int and lo <= value <= hi, "expected a bounded integer")
    return value


def pair(value):
    require(type(value) is list and len(value) == 2, "expected an integer or rational pair")
    return value


def rational(value):
    p, q = pair(value)
    require(
        type(p) is type(q) is int and q >= 1 and gcd(p, q) == 1, "noncanonical rational pair"
    )
    return F(p, q)


def parameter(value):
    y = rational(value)
    require(
        0 < y < 1 and y.denominator <= 4294967295, "invalid accuracy or failure probability"
    )
    return y


def cli_fraction(s):
    if len(s) > 24 or not re.fullmatch(r"(?:0?\.[0-9]+|[1-9][0-9]*/[1-9][0-9]*)", s):
        raise ValueError("use a fraction or a decimal")
    return F(s)


def log_bounds(record, delta, bits, maximum):
    """Check the stored log floor with positive rational partial sums."""
    fields(record, "bits floor")
    work = integer(record["bits"], bits, bits + 640)
    require(
        work == bits + maximum.numerator.bit_length() - maximum.denominator.bit_length() + 16,
        "log precision not bound to the range",
    )
    a = integer(record["floor"], 0, 1 << (work + 6))
    t = 2 / delta
    power = 0
    while t >= 2:
        power += 1
        t /= 2
    low = high = F(0)
    N = work // 3 + 80
    for weight, z in ((power, F(1, 3)), (1, (t - 1) / (t + 1))):
        # The omitted positive tail after z^(2N-1) is bounded by
        # 2 z^(2N+1) / ((2N+1)(1-z^2)).
        ratio = z * z
        term = 2 * z * weight
        total = F(0)
        for j in range(N):
            total += term / (2 * j + 1)
            term *= ratio
        low += total
        high += total + term / ((2 * N + 1) * (1 - ratio))
    l, h = F(a, 1 << work), F(a + 1, 1 << work)
    require(l <= low <= high < h, "logarithm bracket failed")
    return l, h


def multiply(p, q):
    coeff = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            coeff[i + j] += a * b
    return coeff


def polynomial(rows, q, dust):
    """Return integer peak coefficients, variable t and dyadic scale exponent.

    For a binary spectrum t=(2x-1)^2. Write S_j=2^j (x^j+(1-x)^j).
    Then S_{j+1}=2 S_j-(1-t)S_{j-1}. The exceptional limit uses t=x.
    """
    if dust:
        return [0, 0, 0, 0, 0, 1, 0, 0, -2, 0, 1], 0
    degree = 2 * q + 1
    S = [[2], [2]]
    for _ in range(2, degree + 1):
        nxt = multiply(S[-2], [-1, 1])
        for i, v in enumerate(S[-1]):
            nxt[i] += 2 * v
        S.append(nxt)
    peak = [1]
    for u, v, w in rows:
        # Expand z w_i(z) directly in the monomial basis.
        poly = [0] * (2 * u + 1) + [1]
        for repeat, p in ((2 * v, [1, -1]), (2 * w, [1, 1])):
            for _ in range(repeat):
                poly = multiply(poly, p)
        arm = [0] * (q + 1)
        for j, b in enumerate(poly):
            if b:
                for i, a in enumerate(S[j]):
                    if a:
                        arm[i] += a * b * (1 << (degree - j))
        peak = multiply(peak, arm)
    return peak, 2 * degree


def horner(poly, num, bits):
    val = poly[-1]
    for power, a in enumerate(reversed(poly[:-1]), 1):
        val = val * num + (a << (bits * power))
    return val


def stationary(peak, left, bits, dust):
    """Certify a single increasing then decreasing branch on the whole interval."""
    slope = [i * value for i, value in enumerate(peak) if i]
    D = len(slope) - 1
    # These are the coefficients of (1+z)^D * slope(z/(1+z)).
    coeff = [sum(slope[i] * comb(D - i, j - i) for i in range(j + 1)) for j in range(D + 1)]
    pos = [i for i, v in enumerate(coeff) if v > 0]
    neg = [i for i, v in enumerate(coeff) if v < 0]
    require(pos and neg and max(pos) < min(neg), "global derivative sign certificate failed")
    if dust:
        a, b, tbits = left, left + 1, bits
    else:
        a, b, tbits = (2 * left - (1 << bits)) ** 2, (2 * left + 2 - (1 << bits)) ** 2, 2 * bits
    require(
        horner(slope, a, tbits) > 0 >= horner(slope, b, tbits),
        "peak cell does not straddle the critical point",
    )
    return horner(peak, a, tbits), (len(peak) - 1) * tbits


def cell_upper(rows, q, left, bits, dust):
    den = 1 << bits
    if dust:
        # Bound x^5 and the positive second factor separately. In the
        # latter, -2x^3 is largest at the left edge of the cell.
        v = den**5 - 2 * left**3 * den**2 + (left + 1) ** 5
        require(v > 0, "dust upper bound")
        return (left + 1) ** 5 * v, 10 * bits
    result = 1
    for a, b, c in rows:
        arm = 0
        for hi in (left + 1, den - left):
            # Atom interval [(hi-1)/den,hi/den].
            vals = (hi, den + 1 - hi, den + hi)
            powers = (2 * a + 1, 2 * b, 2 * c)
            arm += prod(v**e for v, e in zip(vals, powers))
        result *= arm
    return result, (4 * q + 2) * bits


def moments(record, rows, q, k, scale, dust, vbits):
    fields(record["peak"], "model left bits")
    data = record["peak"]
    require(data["model"] == ("dust" if dust else "binary"), "wrong spectrum model")
    bits = integer(data["bits"], vbits, 1024)
    left = integer(data["left"], 1 if dust else (1 << (bits - 1)) + 1, (1 << bits) - 2)
    p, offset = polynomial(rows, q, dust)
    base, shift = stationary(p, left, bits, dust)
    high, exp = cell_upper(rows, q, left, bits, dust)
    require(base > 0 and high > 0, "nonpositive maximum")

    # Work with shifted integers to avoid serializing huge fractions.
    # The lower point and upper box are rounded out only after powering.
    def scaled(value, power, sign):
        exponent = power * (k // 2) - vbits
        top = sign * scale.numerator * value ** (k // 2)
        return sign * (top // (scale.denominator << exponent))

    l, h = pair(record["V"])
    require(type(l) is type(h) is int and 0 < l <= h <= l + 2, "moment endpoints")
    require(
        l == scaled(base, shift + offset, 1) and h == scaled(high, exp, -1),
        "moment enclosure mismatch",
    )
    return F(l, 1 << vbits), F(h, 1 << vbits), F(left, 1 << bits), F(left + 1, 1 << bits)


def check_rounds(n, lo, hi, eta, logarithm):
    """Both endpoints must prove the same ceiling, including the lower one."""
    require(type(n) is int and n > 0, "rounds must be a positive integer")
    a, b = logarithm
    require(
        (n - 1) * eta**2 < 2 * lo * a <= 2 * hi * b <= n * eta**2,
        "integer round count not certified",
    )
    return n


def shape(record, k, q, name):
    specs = record["rows"]
    pair(specs)
    powers = []
    norms = []
    for row in specs:
        fields(row, "copies powers norm2")
        integer(row["copies"], k // 2, k // 2)
        roots = row["powers"]
        require(type(roots) is list and len(roots) == 3, "three root counts")
        a, b, c = [integer(i, 0, q) for i in roots]
        require(a + b + c == q, "degree cap")
        if b == c:
            # On y=x^2 in [0,1] maximize y^a (1-y)^(b+c).
            norm = F(a, q) ** a * F(b + c, q) ** (b + c)
        else:
            require(b + c == 1, "unexpected unpaired row")
            norm = F(4)
        require(rational(row["norm2"]) == norm, "squared norm mismatch")
        powers.append((a, b, c))
        norms.append(norm)
    expected = (
        [(q - 1, 1, 0), (q - 1, 0, 1)] if name == "separate" else [(q, 0, 0), (q - 2, 1, 1)]
    )
    require(powers == expected, "unexpected assignment")
    total = [k * sum(column) for column in zip(*powers)]
    require(total == [2 * k * (q - 1), k, k], "squared product identity")
    return powers, prod(norms) ** (k // 2)


def verify(record, expected=None):
    """Return independently checked quantities for reporting."""
    fields(record, "format request log moment_bits p controls plans")
    require(record["format"] == "beta-filter-1", "unknown certificate format")
    inp = record["request"]
    fields(inp, "k q eta delta")
    k = integer(inp["k"], 2, 32)
    q = integer(inp["q"], 2, 128)
    require(k % 2 == 0 and k * q <= 512, "width or degree")
    eta, delta = parameter(inp["eta"]), parameter(inp["delta"])
    actual = {"k": k, "q": q, "eta": eta, "delta": delta}
    if expected is not None:
        require(
            type(expected) is dict
            and all(
                key in actual and type(v) is type(actual[key]) and actual[key] == v
                for key, v in expected.items()
            ),
            "different requested experiment",
        )
    p = F((q - 1) ** (q - 1), q**q)
    require(rational(record["p"]) == p, "filter normalization")
    vbits = integer(record["moment_bits"], 96, 288)
    require(vbits % 64 == 32, "unsupported precision")
    log = log_bounds(record["log"], delta, vbits, (4 / p) ** (2 * k))
    controls = record["controls"]
    fields(controls, "pure_trace mixed_trace peak_trace")
    integer(controls["pure_trace"], 0, 0)
    mix = (F(1, 2) ** (2 * q - 2) * F(3, 4) / p) ** k
    tm = 2 * F(1, 2) ** k * mix
    require(rational(controls["mixed_trace"]) == tm, "mixed target")
    tl = F(q - 1, q) ** (k // 2)
    th = tl + tm / 2
    require(
        tuple(map(rational, pair(controls["peak_trace"]))) == (tl, th), "filter peak control"
    )
    fields(record["plans"], "paired separate")
    reports = []
    for name in ("separate", "paired"):
        item = record["plans"][name]
        fields(
            item,
            "rows A peak V range_rounds raw_rounds pure_second mixed_second peak_second_lower",
        )
        rows, norms = shape(item, k, q, name)
        A = norms / p**k
        require(A >= 1 and rational(item["A"]) == A, "squared scaling")
        integer(item["pure_second"], 0, 0)
        require(rational(item["mixed_second"]) == A * mix, "mixed second moment")
        require(rational(item["peak_second_lower"]) == A * tl, "peak second moment floor")
        dust = name == "paired" and q == 2
        vl, vh, xl, xh = moments(item, rows, q, k, A * A / norms, dust, vbits)
        require(A * tl <= vh and A * mix <= vh and vl <= A * A, "failed moment controls")
        rn = check_rounds(item["range_rounds"], A * A, A * A, eta, log)
        vn = check_rounds(item["raw_rounds"], vl, vh, eta, log)
        reports.append(
            actual
            | {
                "plan": name,
                "model": "dust" if dust else "binary",
                "x": (xl, xh),
                "A": (A, A),
                "K4": (A * A, A * A),
                "V": (vl, vh),
                "range_rounds": rn,
                "raw_rounds": vn,
                "range_copies": k * rn,
                "raw_copies": k * vn,
                "pure_trace": 0,
                "mixed_trace": (tm, tm),
                "peak_trace": (tl, th),
                "pure_second": 0,
                "mixed_second": (A * mix, A * mix),
                "peak_second_floor": (A * tl, A * tl),
            }
        )
    return reports


def estimate(record, plan, positive, negative):
    """From an exact signed histogram, compute the raw-moment statistic.

    The sample size is fixed by the verified plan. All other trials have
    zero payoff. No assumption about independence is checked by this code.
    """
    rows = verify(record)
    require(type(plan) is str and plan in ("paired", "separate"), "unknown plan")
    row = next(r for r in rows if r["plan"] == plan)
    n = row["raw_rounds"]
    integer(positive, 0, n)
    integer(negative, 0, n - positive)
    a = row["A"][0]
    t = row["eta"] / row["V"][1]
    return (positive - negative) * 6 * a / (n * (6 + (t * a) ** 2))


def number(x, up, digits):
    """Significant figures rounded in the requested direction."""
    if x < 0:
        return "-" + number(-x, not up, digits)
    if not x:
        return "0"
    power = (x.numerator.bit_length() - x.denominator.bit_length()) * 30103 // 100000
    while x < F(10) ** power:
        power -= 1
    while x >= F(10) ** (power + 1):
        power += 1
    unit = F(10) ** (power - digits + 1)
    num = -((-x) // unit) if up else x // unit
    if num >= 10**digits:
        num //= 10
        power += 1
    raw = str(num)
    if -3 <= power < digits:
        dot = power + 1
        if dot <= 0:
            return "0." + "0" * (-dot) + raw
        return raw[:dot] + ("." + raw[dot:] if dot < digits else "")
    return raw[0] + "." + raw[1:] + f"e{power:+d}"


def display(bounds, digits=9):
    a, b = bounds
    return number(a, False, digits), number(b, True, digits)


def table(rows):
    stream = StringIO(newline="")
    output = csv.writer(stream, lineterminator="\n")

    def sort(v):
        return v["k"], v["q"], v["eta"], v["delta"], v["plan"] == "paired"

    rows = sorted(rows, key=sort)
    require(rows and len(set(map(sort, rows))) == len(rows), "missing or repeated case")
    for index, entry in enumerate(rows):
        values = []
        names = []
        for key, val in entry.items():
            if type(val) is tuple:
                names.extend((key + "_lo", key + "_hi"))
                values.extend(display(val, 13))
            else:
                names.append(key)
                values.append(str(val))
        if index == 0:
            output.writerow(names)
        output.writerow(values)
    return stream.getvalue()


def describe(rows):
    def compact(bound):
        a, b = display(bound)
        return a if a == b else f"[{a}, {b}]"

    h = rows[0]
    print(f"Verified k={h['k']}, q={h['q']}, eta={h['eta']}, delta={h['delta']}")
    print(
        f"Trace controls   pure 0   equal pair {compact(h['mixed_trace'])}   peak pair {compact(h['peak_trace'])}"
    )
    for row in rows:
        print(f"{row['plan']}   A = K^2 in {compact(row['A'])}   K^4 in {compact(row['K4'])}")
        label = (
            "one large eigenvalue with a diffuse tail"
            if row["model"] == "dust"
            else "two eigenvalues"
        )
        print(f"  Supremum of E[X^2] in {compact(row['V'])}   ({label})")
        print(
            f"  Sufficient independent rounds   range {row['range_rounds']}   raw moment {row['raw_rounds']}"
        )


def main():
    cli = ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("certificates", nargs="+", type=Path)
    cli.add_argument("--k", type=int)
    cli.add_argument("--q", type=int)
    cli.add_argument("--eta", type=cli_fraction)
    cli.add_argument("--delta", type=cli_fraction)
    out = cli.add_mutually_exclusive_group()
    out.add_argument("--csv", action="store_true", help="emit a CSV of verified bounds")
    out.add_argument("--compare", type=Path, help="verify the saved CSV byte for byte")
    args = cli.parse_args()
    expected = {
        v: getattr(args, v) for v in ("k", "q", "eta", "delta") if getattr(args, v) is not None
    }
    try:
        groups = [verify(read(path), expected) for path in args.certificates]
        if args.csv or args.compare is not None:
            raw = table([r for group in groups for r in group]).encode("ascii")
            if args.csv:
                sys.stdout.buffer.write(raw)
            else:
                with args.compare.open("rb") as f:
                    require(f.read(len(raw) + 1) == raw, "CSV differs from checked results")
                print(
                    f"Verified {len(groups)} experiments, {2 * len(groups)} plans and the complete CSV."
                )
        else:
            for group in groups:
                describe(group)
    except (ArithmeticError, ValueError, OSError, RecursionError) as err:
        cli.error(str(err))


if __name__ == "__main__":
    main()
