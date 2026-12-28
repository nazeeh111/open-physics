#!/usr/bin/env python3
"""Second expansion of the four corners.

Evaluate each endpoint directly. Compute the cross term between the
original factors and their changes, then subtract the square of each
change. This program never forms the modified factors. For the eight
auxiliary squares it projects both sides of each pairing.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path

check = run_path(str(Path(__file__).with_name("check.py")))
inc = check["INC"]
core = inc["C"]
word = inc["V"]
require = check["require"]
E, M, J = inc["E"], inc["M"], check["J"]


def allowed_axes(p, q):
    return [
        (f, g) for f, g in core["GROUP"]
        if f[p // 4] == p // 4 and g[p % 4] == p % 4
        and f[q // 4] == q // 4 and g[q % 4] == q % 4
    ]


def pairings(block, chosen, alpha):
    (x, y, p, q, c, d), desc, factor = block
    rows = [(core["checked_row"](r), u, w) for r, u, w in desc]
    group = allowed_axes(c, d)
    ng = len(group)
    chars = []
    for a, b in product(range(16), repeat=2):
        if a & p != a or b & q != b:
            continue
        first = (16 * x + a,) if a else ()
        second = (16 * y + b,) if b else ()
        chars.append((first, second, core["sign"](a, c) * core["sign"](b, d)))

    def compose(t, u):
        return tuple(t[z] for z in u)

    cache = {}

    def convolution(key):
        if key in cache:
            return cache[key]
        terms = []
        u, w, s, z = key
        weight = core["weight"]
        for f, g in group:
            k = sum(
                weight(u, h) * weight(w, l) *
                weight(s, compose(h, f)) * weight(z, compose(l, g))
                for h, l in group
            )
            if k:
                terms.append((f, g, k))
        cache[key] = terms
        return terms

    def accumulate(j, k, coefficient):
        if not coefficient:
            return
        r, u, w = rows[j]
        (t, e, h), s, z = rows[k]
        for f, g, mult in convolution((u, w, s, z)):
            a = core["relabel"](e, f, g)
            b = core["relabel"](h, f, g)
            for first, second, character in chars:
                right = t, core["join"](first, a), core["join"](second, b)
                key, sig = core["entry"](r, right)
                if sig:
                    crossing = core["sign"](core["charge"](second), core["charge"](a))
                    out[key] += sig * mult * character * crossing * coefficient

    out = Counter()
    scale, rem = divmod(J * M, len(chars) * ng**2 * E**2)
    require(rem == 0, "character denominator")
    for j, h in zip(chosen, alpha, strict=True):
        for k, f in enumerate(factor):
            accumulate(j, k, 20 * ng * scale * inc["dot"](h, f))
        for k, f in zip(chosen, alpha, strict=True):
            accumulate(j, k, -scale * inc["dot"](h, f))
    return out


def square_terms(data, step, joint):
    unit, rem = divmod(J * M, 256 * E * E)
    require(rem == 0, "projection denominator")
    out = Counter()
    for i, mat in data["factors"]:
        if i == 12:
            terms = [[(core["checked_row"](row), 16)] for row in step["rows"]]
        else:
            h, _, _, inputs, _ = joint[i // 4]
            x = i % 4
            terms = [
                word["projected"](h, x, core["checked_row"](row))
                for y, *row in inputs if x == y
            ]
        require(len(terms) == len(mat), "auxiliary rows")
        for j, a in enumerate(terms):
            for k, b in enumerate(terms[:j+1]):
                z = -unit * (1 + (j != k)) * inc["dot"](mat[j], mat[k])
                if not z:
                    continue
                for (u, g), (w, f) in product(a, b):
                    key, sign = core["entry"](u, w)
                    if sign:
                        out[key] += z * g * f * sign
        print("Auxiliary square", i, len(mat), len(mat[0]), flush=True)
    return out


def endpoint(lam, data, step, original, common, corrections):
    # Use the trial equations at the specified point itself. A one-sided
    # test has value lambda times the corresponding moment at the true
    # limit, so the comparison as a whole is affine in lambda.
    _, _, short, projection = original
    out = Counter(common)
    inc["prices"](out, short, projection, inc["K"] - E * lam)
    eq = check["equations"](data, step)
    eq = [(rule, weight + (step["eq"][i][1] if i < len(step["eq"]) else 0))
          for i, (rule, weight) in enumerate(eq)]
    linear = list(step["linear"])
    linear[2] = 0
    inc["vlin"](out, {"linear": linear, "eq": eq}, E * lam)
    for k, value in corrections.items():
        out[k] += Q(value, J)
    return {k: J * v for k, v in out.items() if v}


def main():
    require(__debug__, "run with assertions enabled")
    data, centers = check["load_data"](), check["table"]()
    step = check["json"].loads(inc["pinned"](inc["HERE"] / "steps.json.gz", inc["DIGEST"]))
    original = inc["fetch"]()
    joint, bob, _, _ = original
    common = Counter()
    inc["variations"](common, inc["setup"](joint, bob), step["step"])
    inc["extra"](common, step["factors"], joint, step["rows"])
    adjustments = Counter()
    for i, rows, a in zip(data["ids"], data["rows"], data["alpha"], strict=True):
        require(len(set(rows)) == len(rows), "row multiplicity")
        adjustments.update(pairings(centers[i], rows, a))
        print("Projected block", i, len(rows), flush=True)
    adjustments.update(square_terms(data, step, joint))
    high, low = check["ELL"], 4 * check["CUT"]
    a = endpoint(high, data, step, original, common, adjustments)
    b = endpoint(low, data, step, original, common, adjustments)
    delta = E * (low - high)
    rate = {i: (a.get(i, 0) - b.get(i, 0)) / (-delta) for i in set(a) | set(b)}
    result = []
    for line, digest in zip((a, rate), check["DIGESTS"], strict=True):
        require(all(t == int(t) for t in line.values()), "integrality")
        clean = {k: int(t) for k, t in line.items() if t}
        require(inc["digest"](clean) == digest, "signed expansion")
        print(len(clean), digest)
        result.append(clean)
    output = check["summarize"](result, check["CUT"])
    print("Four strict inequalities verified", output["upper"])


if __name__ == "__main__":
    main()
