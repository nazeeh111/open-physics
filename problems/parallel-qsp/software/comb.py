#!/usr/bin/env python3
"""Emit and certify direct, signed and mixed Gaussian comb filters."""

from argparse import ArgumentParser
from collections import defaultdict
from math import asin, cos, sqrt
from pathlib import Path

from comb_bound import X, Y
from comb_check import check, digest, parameters
from solve import save
from verify import read


def cosines(m, p):
    # Differentiate (1+6z+z²)^(2p). Use only the first half of its coefficients.
    c = [1, 12 * p]
    for k in range(1, 2 * p):
        t, r = divmod(6 * (2 * p - k) * c[-1] + (4 * p + 1 - k) * c[-2], k + 1)
        if r:
            raise ArithmeticError("walk division")
        c.append(t)

    def a(j):
        return c[2 * p - abs(j)] if abs(j) <= 2 * p else 0

    return [
        (1 if j == 0 else 2 * (-1) ** j) * (3 * a(j) + a(j - m) + a(j + m))
        for j in range(2 * p + m + 1)
    ]


def folded(c, b, tail=0):
    terms = defaultdict(int)
    for j in range(tail, len(c)):
        v = c[j]
        if j == 0:
            terms[()] += v
        elif j <= b:
            terms[(j,)] += 2 * v
            terms[()] -= v
        else:
            terms[(j - b, b)] += 8 * v
            terms[(b,)] -= 4 * v
            terms[(j - b,)] -= 4 * v
            terms[(2 * b - j,) if j < 2 * b else ()] -= 2 * v
            terms[()] += 3 * v
    return clean(terms)


def clean(d):
    return {k: v for k, v in d.items() if v}


def appendix(c):
    # Martyn et al., Appendix E, descending recurrence specialized to two bins.
    c = c.copy()
    terms = defaultdict(int)
    for j in range(len(c) - 1, 1, -1):
        u = c[j]
        a, t = divmod(j, 2)
        if t:
            c[j - 2] -= u
            u *= 2
        for k, w in enumerate((1, -8, 8)):
            word = (a,) * k
            if t:
                terms[word] -= u * w
                terms[(1,) + word] += 2 * u * w
            else:
                terms[word] += u * w
    terms[(1,)] += 2 * c[1]
    terms[()] += c[0] - c[1]
    return clean(terms)


def schedules(m, p):
    c = cosines(m, p)
    b = len(c) // 2
    s = b // 2
    odd = defaultdict(int)
    odd[(1,)] = c[0]
    for j, v in enumerate(c[1:s], 1):
        odd[(2 * j - 1,)] += v // 2
        odd[(2 * j + 1,)] += v // 2
    return {
        "signed": folded(c, b),
        "appendix": appendix(c),
        "parallel": folded(c, b, s),
        "serial": clean(odd),
    }


def proposals(m, p):
    # This is only a locator. Both sides of each reported interval
    # must pass the separate fixed point proof on the whole domain.
    beta = sqrt(5) / 4
    alpha = sqrt(1 + 2 * beta)

    def evaluate(x, j):
        u = (1 - x * x / 2) ** p
        t = cos(m / 2 * asin(x))
        if j:
            return u * (t * t - alpha * t + beta) / (1 - alpha + beta)
        return u * u * x * (1 + 4 * (2 * t * t - 1) ** 2) / 5

    points = []
    ceilings = []
    n = 64 * (m + int(sqrt(p)))
    for j in range(2):
        vals = [evaluate(i / (2 * n), j) for i in range(n + 1)]
        candidates = [(vals[0], 0.0), (vals[-1], 0.5)]
        for i in range(1, n):
            if not vals[i - 1] <= vals[i] >= vals[i + 1] or vals[i] == 0:
                continue
            l, r = (i - 1) / (2 * n), (i + 1) / (2 * n)
            for _ in range(68):
                u, v = (2 * l + r) / 3, (2 * r + l) / 3
                if evaluate(u, j) < evaluate(v, j):
                    l = u
                else:
                    r = v
            x = (l + r) / 2
            candidates.append((evaluate(x, j), x))
        peak, point = max(candidates)
        points.append(round(point * X))
        ceilings.append(Y if j == 1 and peak <= 1 + 1e-12 else round(peak * Y) + 512)
    return {"witness": points, "ceilings": ceilings}


def tighten(words, b, Z):
    # Recompute the serial coefficients from W_j in the C_j basis,
    # then multiply the entire low sum by x.
    low = [0] * (b // 2)
    high = {}
    for word, v in words["signed"].items():
        if not word:
            low[0] += v
        elif len(word) == 1 and word[0] < b // 2:
            low[0] += v // 2
            low[word[0]] += v // 2
        else:
            high[word] = v
    odd = defaultdict(int)
    odd[(1,)] += low[0]
    for j, v in enumerate(low[1:], 1):
        odd[2 * j - 1,] += v // 2
        odd[2 * j + 1,] += v // 2
    words["serial"] = clean(odd)
    words["parallel"] = high
    return [(w[0], v / Z) for w, v in words["serial"].items()]


def propose_tightening(terms, b):
    from math import acos

    def response(x):
        t = acos(x)
        return sum(v * cos(j * t) for j, v in terms)

    n = 64 * b
    i = max(range(n + 1), key=lambda k: abs(response(k / n)))
    l, r = max(0, i - 1) / n, min(i + 1, n) / n
    for _ in range(72):
        u, v = (2 * l + r) / 3, (2 * r + l) / 3
        if abs(response(u)) < abs(response(v)):
            l = u
        else:
            r = v
    x = (l + r) / 2
    return [round(x * X), round(abs(response(x)) * Y) + 500]


def solve(m, p):
    parameters(m, p)
    proof = {
        "format": "pqsp-comb-1",
        "m": m,
        "p": p,
        "direct": [p // 2 - m // 4, p // 2 + m // 4],
        "norms": proposals(m, p),
        "schedules": {k: digest(v) for k, v in schedules(m, p).items()},
    }
    first = check(proof, (m, p))

    def count(scale, a):
        return -(-(scale * a * a) // 1)

    if (
        any(
            count(t, first["mix_lower"]) != count(t, first["mix"])
            for t in (73780, 11805 * p)
        )
        and p <= 160
    ):
        words = schedules(m, p)
        b = p + m // 2
        proof["tight"] = propose_tightening(tighten(words, b, 5 * 8 ** (2 * p)), b)
        proof["schedules"] = {k: digest(v) for k, v in words.items()}
        check(proof, (m, p))
    return proof


def emit(doc):
    m, p = doc["m"], doc["p"]
    check(doc, (m, p))
    words = schedules(m, p)
    denom = 5 << (6 * p)
    tail = sum(map(abs, cosines(m, p)[(2 * p + m) // 4 :]))
    cap = doc["norms"]["ceilings"][0] * denom + tail * Y
    if "tight" in doc:
        tighten(words, p + m // 2, denom)
        cap = doc["tight"][1] * denom
    return {
        "format": "pqsp-comb-terms-1",
        "m": m,
        "p": p,
        "denominator": denom,
        "serial_bound": [cap, Y * denom],
        "terms": {
            k: [[list(w), a] for w, a in sorted(v.items())] for k, v in words.items()
        },
    }


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument("m", type=int)
    a.add_argument("p", type=int)
    a.add_argument("output", type=Path)
    a.add_argument(
        "--emit", type=Path, help="also write all integer schedules to a separate JSON"
    )
    args = a.parse_args()
    if args.output.exists():
        doc = read(args.output)
        check(doc, (args.m, args.p))
    else:
        doc = solve(args.m, args.p)
        save(doc, args.output)
    if args.emit:
        if args.emit.exists():
            raise FileExistsError(args.emit)
        save(emit(doc), args.emit)
        check(doc, (args.m, args.p), terms=read(args.emit))
    print("Verified", args.output)


if __name__ == "__main__":
    main()
