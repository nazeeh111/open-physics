"""Examples and regression checks for spectral-envelope certificates."""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path

from envelope_make import certify, power_polynomials
from envelope_read import check, read, reader_polynomials, verify


def inputs():
    yield "mixed", dict(a=21, powers=[1, 2, 5, 9], scale=[3, 13])
    yield "odd", dict(a=5, powers=[2, 2], scale=[1, 1])
    yield "boundary", dict(a=6, powers=[1] * 3, scale=[1, 1])
    for k, q in ((2, 2), (4, 4), (4, 8), (4, 16), (8, 8), (16, 4), (2, 32)):
        c = Q(q**q, (q - 1) ** (q - 1)) ** k
        yield (
            f"beta-{k}-{q}",
            dict(a=k * (2 * q - 1), powers=[2] * k, scale=[c.numerator, c.denominator]),
        )


def record(t):
    return json.dumps(t, sort_keys=True, separators=(",", ":")) + "\n"


def pair(item):
    return tuple(Q(v, 1 << item["denominator_power"]) for v in item["numerators"])


def check_values(request, result):
    c = Q(*request["scale"])
    a = request["a"]
    powers = request["powers"]

    def f(x):
        y = c * x**a
        for p in powers:
            y *= 1 - x**p
        return y

    def slope(x):
        return f(x) * (Q(a, x) - sum(p * x ** (p - 1) / (1 - x**p) for p in powers))

    peak = pair(result["peak"])
    risk = pair(result["variance"])
    w = Q(*result["samples"]["peak_x"])
    check(peak[0] <= f(w) <= peak[1], "peak witness")
    for j in range(1, 40):
        x = Q(j, 40)
        d = x * (1 - x) * (slope(x) - slope(1 - x)) ** 2
        check(f(x) <= peak[1] and d <= risk[1], "point bound")
    if set(powers) == {2}:
        k = len(powers)
        t = Q(a, a + 2 * k)
        exact_square = c**2 * t**a * (1 - t) ** (2 * k)
        check(peak[0] ** 2 <= exact_square <= peak[1] ** 2, "analytic peak")
    left = power_polynomials(request)
    for key, (poly, _) in reader_polynomials(request).items():
        check(poly == left[key], "power expansion")


def negative(p, doc):
    bad = [
        (p, dict(doc, peak=doc["peak"][:-1])),
        (p, dict(doc, variance=doc["variance"] + "0")),
        (p, dict(doc, variance="0")),
        (p, dict(doc, bits=47)),
        (p, dict(doc, bits=True)),
        (p, dict(doc, skip=True)),
        (dict(p, a=p["a"] + 1), doc),
        (dict(p, a=1), dict(doc, input=dict(p, a=1))),
        (dict(p, a=len(p["powers"]), powers=[1] * len(p["powers"])), doc),
    ]
    for request, m in bad:
        try:
            verify(request, m, 48)
        except ValueError:
            continue
        raise ValueError("invalid certificate passed")
    return len(bad)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--make", type=Path)
    parser.add_argument(
        "--again", action="store_true", help="also compare a new search to each saved record"
    )
    args = parser.parse_args()
    base = args.make or Path(__file__).resolve().parent.parent / "cases" / "envelope"
    if args.make:
        base.mkdir()
    errors = 0
    for name, p in inputs():
        path = base / (name + ".json")
        if args.make:
            doc = certify(p)
            verify(p, doc, 48)
            with path.open("x", encoding="utf-8") as output:
                output.write(record(doc))
        saved = read(path)
        if args.again:
            check(record(saved) == record(certify(p)), "regeneration mismatch")
        report = verify(p, saved, 48)
        check_values(p, report)
        if name in ("mixed", "beta-2-2", "beta-4-16"):
            errors += negative(p, saved)
        print(
            name,
            report["degree"],
            len(saved["peak"]),
            len(saved["variance"]),
            " ".join(
                f"{float(pair(report[key])[0]):.10g}"
                for key in ("peak", "variance", "relative_variance", "ratio_to_degree")
            ),
            flush=True,
        )
        if name == "beta-4-16":
            print("report", record(report), end="", flush=True)
    print("rejections", errors)


if __name__ == "__main__":
    main()
