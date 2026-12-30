"""Check the scalar peak and the worst derivative variance over spectra.

The witness is a pair of binary trees. Inputs are trusted local JSON files.
Only integers, strings, lists and objects are used. No numerical library.
"""

import json
from argparse import ArgumentParser
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

FORMAT = "spectral-envelope-1"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def obj(pairs):
    values = dict(pairs)
    check(len(pairs) == len(values), "duplicate key")
    return values


def reject(_):
    raise ValueError("only integer JSON numbers are supported")


def read(path):
    return json.loads(
        Path(path).read_text(encoding="utf-8"),
        object_pairs_hook=obj,
        parse_float=reject,
        parse_constant=reject,
    )


def data(request):
    check(
        type(request) is dict and set(request) == {"a", "powers", "scale"}, "bad input fields"
    )
    a, terms, scale = request["a"], request["powers"], request["scale"]
    check(type(a) is int and a > 0, "positive exponent a required")
    check(
        type(terms) is list and terms and all(type(s) is int and s >= 1 for s in terms),
        "bad powers",
    )
    k = len(terms)
    check(
        a >= sum(terms) and (a - k) * (a - k - 1) >= 2 * k,
        "binary variance theorem does not apply",
    )
    check(
        type(scale) is list
        and len(scale) == 2
        and all(type(i) is int and i > 0 for i in scale),
        "positive rational scale required",
    )
    return a, terms, Fraction(*scale)


def product(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, z in enumerate(f):
        if z:
            for j, w in enumerate(g):
                out[i + j] += z * w
    return out


def reader_polynomials(request):
    """Integer power coefficients of the peak and risk, each with a multiplier."""
    a, terms, c = data(request)
    m = a + sum(terms)
    p = [0] * a + [1]
    expanded = [comb(a, j) for j in range(a + 1)]
    for s in terms:
        p = product(p, [1] + [0] * (s - 1) + [-1])
        expanded = product(expanded, [(1 << s) - 1] + [-comb(s, j) for j in range(1, s + 1)])
    odd = [i * expanded[i] for i in range(2, m + 1, 2)]
    risk = product([0, 1, -1], product(odd, odd))
    return {"peak": (p, c), "variance": (risk, c * c / 4 ** (m - 1))}


def root_row(poly):
    """At degree d, multiply each Bernstein coefficient by d!."""
    d = len(poly) - 1
    fac = [factorial(i) for i in range(d + 1)]
    terms = [v * fac[j] * fac[d - j] for j, v in enumerate(poly)]
    return [
        sum(comb(i, j) * v for j, v in enumerate(terms[: i + 1]) if v) for i in range(d + 1)
    ], fac[-1]


def halves(row):
    d = len(row) - 1
    left = [0] * (d + 1)
    right = [0] * (d + 1)
    col = row.copy()
    for width in range(d, -1, -1):
        left[d - width] = col[0] << width
        right[width] = col[width] << width
        for j in range(width):
            col[j] += col[j + 1]
    return left, right


def bounds(poly, tree):
    check(type(tree) is str and tree and set(tree) <= {"0", "1"}, "malformed tree")
    row, den = root_row(poly)
    d = len(poly) - 1
    stack = [(row, den, 0, 0)]
    low = high = Fraction(0)
    sample = None
    for code in tree:
        check(stack, "extra split or leaf")
        row, scale, i, j = stack.pop()
        if code == "1":
            l, r = halves(row)
            stack.append((r, scale << d, 2 * i + 1, j + 1))
            stack.append((l, scale << d, 2 * i, j + 1))
        else:
            high = max(high, Fraction(max(row), scale))
            for a, x in [(row[0], i), (row[-1], i + 1)]:
                if a * low.denominator > low.numerator * scale:
                    low = Fraction(a, scale)
                    sample = Fraction(x, 1 << j)
    check(not stack, "incomplete partition")
    check(0 < low <= high, "no positive sample")
    return low, high, sample


def enclose(lo, hi, bits):
    check(0 < lo <= hi, "bad range")
    p = max(0, bits + 5 + lo.denominator.bit_length() - lo.numerator.bit_length())
    a = (lo.numerator << p) // lo.denominator
    b = -((-hi.numerator << p) // hi.denominator)
    check(0 < a <= b and ((b - a) << bits) <= a, "requested relative precision not certified")
    return {"numerators": [a, b], "denominator_power": p}


def verify(request, proof, bits=36):
    values = reader_polynomials(request)
    check(type(bits) is int and bits >= 1, "invalid precision")
    check(
        type(proof) is dict and set(proof) == {"format", "input", "bits", "peak", "variance"},
        "proof keys",
    )
    check(proof["format"] == FORMAT, "unknown proof format")
    data(proof["input"])
    check(request == proof["input"], "certificate for different window")
    b = proof["bits"]
    check(type(b) is int and bits <= b <= 512, "requested precision not met or out of range")
    results = {}
    for name, (poly, scale) in values.items():
        low, high, witness = bounds(poly, proof[name])
        results[name] = low * scale, high * scale, witness
    l, h, x = results["peak"]
    v, w, z = results["variance"]
    degree = request["a"] + sum(request["powers"])
    return dict(
        degree=degree,
        bits=b,
        peak=enclose(l, h, b),
        variance=enclose(v, w, b),
        relative_variance=enclose(v / (h * h), w / (l * l), b),
        ratio_to_degree=enclose(v / (degree * h * h), w / (degree * l * l), b),
        samples=dict(
            peak_x=[x.numerator, x.denominator], variance_square=[z.numerator, z.denominator]
        ),
    )


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("window")
    p.add_argument("proof")
    p.add_argument("--bits", type=int, default=36, help="minimum guaranteed relative bits")
    args = p.parse_args()
    print(json.dumps(verify(read(args.window), read(args.proof), args.bits), sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error
