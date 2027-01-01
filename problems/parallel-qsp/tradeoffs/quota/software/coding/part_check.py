"""Check the rational construction and its tuning without expanding the anchors."""

import json
from argparse import ArgumentParser
from fractions import Fraction as F
from math import prod
from pathlib import Path

FORMAT = "pqsp-prescribed-partition-1"


def need(test, reason):
    if not test:
        raise ValueError(reason)


def read(path):
    def pairs(p):
        need(len(dict(p)) == len(p), "duplicate JSON field")
        return dict(p)

    return json.loads(Path(path).read_bytes(), object_pairs_hook=pairs)


def rational(value):
    need(type(value) is str, "expected a quoted rational")
    return F(value)


def components(items):
    need(
        type(items) is list and all(type(z) is int and z > 0 for z in items) and items,
        "give a nonempty JSON list of positive integers",
    )
    p = max(32, len(items))
    total = sum(items)
    w = [2 * p * z - total for z in items + [0] * (2 * p - len(items))]
    W = max(map(abs, w))
    eps = F(1, 100 * p * p * W * W)
    return p, w, eps


def power(base, k, bits):
    """Outward dyadic repeated squaring, enclosing a nonnegative rational power."""
    need(base >= 0 and k >= 0, "negative term")
    scale = 1 << bits
    lo = base.numerator * scale // base.denominator
    hi = -(-base.numerator * scale // base.denominator)
    a = b = scale
    while k:
        if k & 1:
            a = a * lo // scale
            b = -(-b * hi // scale)
        k >>= 1
        if k:
            lo = lo * lo // scale
            hi = -(-hi * hi // scale)
    return F(a, scale), F(b, scale)


def verify(items, proof):
    need(
        type(proof) is dict
        and set(proof) == {"format", "m", "n", "delta", "interval", "quadratics", "heights"},
        "fields",
    )
    need(proof["format"] == FORMAT, "format")
    p, w, eps = components(items)
    m, L = 4 * p + 1, 10000 * p * p
    n = 2 * L + 2 * p
    need(
        type(proof["m"]) is type(proof["n"]) is int and (proof["m"], proof["n"]) == (m, n),
        "degrees",
    )
    delta = rational(proof["delta"])
    need(1 - F(2, p) <= delta <= 1 - F(1, 4 * p), "delta out of range")
    g, v = 1 - F(1, 100 * p), 3 * (1 - F(1, 100 * p)) * delta
    b, a = 5 * g / 3 - 1, 4 * g / 3
    r = 2 * p

    # Check the exact scaled monic factors. The second representation
    # has rational heights, with upward rounding tighter than required.
    need(
        type(proof["quadratics"]) is type(proof["heights"]) is list
        and len(proof["quadratics"]) == len(proof["heights"]) == 2 + 2 * p,
        "sites",
    )
    rho = eps / (10000 * n)
    rounded = []
    exact = []
    for i, (raw, imag) in enumerate(zip(proof["quadratics"], proof["heights"], strict=True)):
        need(type(raw) is list and len(raw) == 3 and type(raw[2]) is int, "site shape")
        x, h = map(rational, raw[:2])
        count = raw[2]
        f = rational(imag)
        beta = 1 / (x * x + h)
        linear = -2 * x * beta
        if i < 2:
            need((linear, beta, count) == (a * (2 * i - 1), b, L), "anchor coefficients")
        else:
            j = i - 1
            t = eps * w[j - 1] + eps * eps * F(2 * j - 2 * p - 1, 2 * p)
            need((linear, beta, count) == (0, v * (1 + t) - 1, 1), "neutral coefficients")
        need(
            F(45, 100) < h < F(65, 100)
            and f > rho
            and (f - rho) ** 2 <= h <= f * f <= h + 2 * rho,
            "height rounding",
        )
        need(f.denominator.bit_count() == 1, "nondyadic height")
        exact.append((x, h, count))
        rounded.append((x, f * f, count))
    need(rounded[0][1] == rounded[1][1], "asymmetric rounding")
    for types in (exact, rounded):
        need(len({(x, h) for x, h, c in types}) == len(types), "sites merged")

    # Check both decay inequalities for the rounded pair directly.
    x, h, _ = rounded[0]
    beta = 1 / (x * x + h)
    coeff = 2 * x * beta
    loss = 1 - (1 + beta) ** 2 + coeff**2
    need(
        loss + F(9, 25) * beta**2 > F(15, 100) and F(16, 25) * loss > F(1, 100 * p),
        "rounded product does not meet the two decay tests",
    )

    # At fixed delta, J0 is maximized at the unique zero of its log derivative.
    # For y>=0, M decreases on this interval, while B and N increase.
    need(type(proof["interval"]) is list and len(proof["interval"]) == 2, "bracket")
    s, t = map(rational, proof["interval"])
    need(0 <= s <= t <= F(1, 100 * p), "probe interval")

    def values(y):
        return 1 - a * y + b * y * y, 1 + a * y + b * y * y, 1 + (v - 1) * y * y

    def slope(y):
        A, B, N = values(y)
        return (
            (L - r) * (2 * b * y - a) / A
            + (L - r + p - 1) * (2 * b * y + a) / B
            + p * 2 * (v - 1) * y / N
        )

    need(slope(s) >= 0 >= slope(t), "stationary point not bracketed")
    A, B, N = values(s)
    C, D, U = values(t)
    bits = eps.denominator.bit_length() + L.bit_length() + 64
    lo = power(C * D, L - r, bits)[0]
    hi = power(A * B, L - r, bits)[1]
    norm = 3 * g**m * delta**p
    lower = norm * lo * B ** (p - 1) * N**p
    upper = norm * hi * D ** (p - 1) * U**p
    need(1 + eps / 10 <= lower <= upper <= 1 + eps / 6, "calibration failed")
    return {
        "epsilon": eps,
        "lower": lower,
        "upper": upper,
        "exact": exact,
        "rounded": rounded,
        "m": m,
        "n": n,
        "probe": s,
    }


def compare_subset(items, info, chosen):
    """Direct greedy minimum over each class for one supplied equal-sum witness."""
    p = (info["m"] - 1) // 4
    need(
        type(chosen) is list and all(type(i) is int and 0 <= i < len(items) for i in chosen),
        "subset indices",
    )
    need(
        len(chosen) == len(set(chosen)) and 2 * sum(items[i] for i in chosen) == sum(items),
        "not an equal-sum partition",
    )
    outside = set(chosen) | set(range(p, p + p - len(chosen)))
    eps = info["epsilon"]
    ans = []

    for key in ("exact", "rounded"):
        types = info[key]
        for direction in (1, -1):
            group = {0} | {2 + i for i in range(2 * p) if i not in outside}
            if direction < 0:
                group = set(range(len(types))) - group
            x, y = direction, direction * info["probe"]
            val = [[((z - a) ** 2 + h) / (a * a + h) for a, h, _ in types] for z in (x, y)]
            left, cap = info["m"], 2 * p
            row = [0] * len(types)
            for i in sorted(range(len(row)), key=lambda j: val[0][j] / val[1][j]):
                take = min(left, types[i][2])
                if i in group:
                    take = min(take, cap)
                    cap -= take
                left -= take
                row[i] = take
            need(left == 0, "infeasible class")
            other = [c - k for (_, _, c), k in zip(types, row, strict=True)]
            pairs = min(other[:2])
            other[0] -= pairs
            other[1] -= pairs
            scalar = prod(
                v**k
                for vs, counts in zip(val, (row, other), strict=True)
                for v, k in zip(vs, counts, strict=True)
            )
            lower = (
                scalar
                * power(
                    val[1][0] * val[1][1],
                    pairs,
                    eps.denominator.bit_length() + pairs.bit_length() + 64,
                )[0]
            )
            need(lower > 1 + eps / 30, "insufficient direct class price")
            ans.append(lower)
    return min(ans)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("record", type=Path)
    parser.add_argument("--subset", type=Path, help="a list of zero-based input indices")
    args = parser.parse_args()
    numbers = read(args.input)
    result = verify(numbers, read(args.record))
    print("Calibration and both site representations checked.")
    print("n", result["n"], "m", result["m"], "epsilon", result["epsilon"])
    if args.subset:
        compare_subset(numbers, result, read(args.subset))
        print("All four class prices exceed one plus epsilon/30.")
