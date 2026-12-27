#!/usr/bin/env python3
"""Regenerate Gaussian comparison data, or verify the released results."""

from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from math import ceil, comb, factorial, isqrt
from pathlib import Path

from cases import transform
from replay import decimal
from verify import convolution, read, require

from reflection_check import check

ORDERS = tuple(range(14, 55, 4))


def cheb(d):
    a, b = [1], [0, 1]
    for _ in range(d):
        v = [0] + [2 * x for x in b]
        for i, c in enumerate(a):
            v[i] -= c
        a, b = b, v
    return a


def series(p):
    n = len(p) // 2
    return [
        sum(Q(p[2 * j]) * comb(2 * j, j - i) / 4**j for j in range(i, n + 1))
        * (2 if i else 1)
        for i in range(n + 1)
    ]


def words(c, cap):
    """A valid decomposition with at most one squared Chebyshev per bin."""
    w = {}

    def put(a, b, t):
        index = tuple(sorted((a, b)))
        w[index] = w.get(index, 0) + t

    for j, v in enumerate(c):
        if j <= cap:
            put(0, j, 2 * v)
            put(0, 0, -v)
        else:
            a = j // 2
            if j % 2 == 0 and a % 2 and a + 1 <= cap:
                a -= 1
            b = j - a
            put(a, b, 8 * v)
            put(0, a, -4 * v)
            put(0, b, -4 * v)
            put(0, b - a, -2 * v)
            put(0, 0, 3 * v)
    return {key: v for key, v in w.items() if v}


def costs(terms, expected, cap):
    """Expand all words in power coordinates before charging them."""
    p = [0] * len(expected)
    total, weighted = Q(0), Q(0)
    unit = 10**18
    for (a, b), v in terms.items():
        require(0 <= a <= b <= cap, "unpackable word")
        z = convolution(cheb(a), cheb(b))
        for j, f in enumerate(convolution(z, z)):
            p[j] += v * f
        total += abs(v)
        weighted += abs(v) * Q(isqrt((1 + b) * unit**2) + 1, unit)
    require(p == expected, "word identity")
    return total, weighted


def sqrt_up(q):
    t = 10**32
    return Q(1 + isqrt(int(q * t * t)), t)


def trials(a):
    return ceil(73780 * a * a)


def prices(p):
    d = (len(p) - 1) // 2
    m = d // 2
    require(d == 2 * m and m % 2 == 1 and p[0] == 1, "Gaussian parity")
    bias = Q(4 ** (d + 1), factorial(d + 1))
    c = series(p)
    require(all(v >= 0 for v in c[::2]) and 2 * c[0] >= sum(p), "dual sign conditions")
    lower = sum(p) - 4 * sum(min(t, 0) for t in c[1::2])
    wide, w = costs(words(c, d), p, d)
    require(wide == lower, "unrestricted signed optimum")
    half, h = costs(words(c, m), p, m)
    require(half >= wide, "interval error")
    # The mixed identity is x R = q + x * sum w_j, with q odd.
    part = [0] * len(p)
    for j in range(m):
        for i, t in enumerate(cheb(2 * j)):
            part[i] += c[j] * t
    require(not any(part[d - 1 :]) and not any(part[1::2]), "odd serial cap")
    tail = [Q(0)] * m + c[m:]
    residual, v = costs(words(tail, m), [x - y for x, y in zip(p, part)], m)
    e0 = sum(Q(1, factorial(i)) for i in range(35))
    serial = sqrt_up(1 / (8 * e0)) + bias + sum(map(abs, tail))
    mixed = serial + residual
    at = sum(q * Q(1, 8) ** j for j, q in enumerate(p[::2]))
    lower_mix_sq = at**2 / 8
    require(mixed**2 >= lower_mix_sq, "mixed interval")
    return dict(
        bias_hi=decimal(bias),
        word_A_lo=decimal(wide, False),
        word_A_hi=decimal(wide),
        word_runs=trials(wide),
        half_A_hi=decimal(half),
        half_runs_hi=trials(half),
        word_weight_hi=decimal(w * w),
        half_weight_hi=decimal(h * h),
        mixed_runs_lo=ceil(73780 * lower_mix_sq),
        mixed_runs_hi=trials(mixed),
        mix_weight_hi=decimal((serial * sqrt_up(Q(d)) + v) ** 2),
    )


def rows(d, path, build):
    poly = transform("gauss", d, 2, 4)
    require(
        poly
        == [
            Q(0) if j % 2 else Q((-4) ** (j // 2), factorial(j // 2))
            for j in range(2 * d + 1)
        ],
        "wrong Taylor polynomial",
    )
    file = path / f"gauss-{d}.json"
    proof = path / f"gauss-{d}.proof.json"
    if build:
        from solve import save

        from reflection import run

        if not file.exists():
            save(list(map(str, poly)), file)
    require(list(map(Q, read(file))) == poly, "wrong input")
    if build and (not proof.exists() or read(proof)["stage"] == "candidate"):
        run(poly, proof, resume=proof.exists(), precision=144 if d >= 54 else 132)
    doc = read(proof)
    result = check(doc, poly)
    lo, hi = result["bounds"]
    require(1 < lo <= hi and trials(lo) == trials(hi), "unresolved amplitude")
    return dict(
        D=d,
        degree=2 * d,
        partitions=result["partitions"],
        patterns=result["patterns"],
        representatives=result["checked"],
        proof_bytes=proof.stat().st_size,
        half_stream=3 ** (d // 4) + 3 ** ((d + 2) // 4),
        excess_lo=decimal(lo - 1, False),
        excess_hi=decimal(hi - 1),
        depth=d,
        direct_runs=trials(hi),
        direct_queries=2 * d * trials(hi),
        direct_copies=2 * trials(hi),
        direct_weight_lo=decimal((1 + d) * lo * lo, False),
        direct_weight_hi=decimal((1 + d) * hi * hi),
        **prices(poly),
    )


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("folder", type=Path)
    arg.add_argument("--build", action="store_true")
    arg.add_argument("--case", type=int, choices=ORDERS)
    a = arg.parse_args()
    if a.build:
        a.folder.mkdir(parents=True, exist_ok=True)
    out = StringIO()
    writer = None
    for d in ORDERS if a.case is None else [a.case]:
        print("Verifying D =", d, flush=True)
        row = rows(d, a.folder, a.build)
        if writer is None:
            writer = DictWriter(out, list(row), lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        print(row, flush=True)
    if a.case is None:
        dest = a.folder / "certified.csv"
        expected = out.getvalue().encode()
        if a.build and not dest.exists():
            dest.write_bytes(expected)
        require(dest.read_bytes() == expected, "table does not match certificates")


if __name__ == "__main__":
    main()
