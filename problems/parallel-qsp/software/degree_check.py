"""Verify a prescribed pair of degrees for a Chebyshev power.

All search directions are untrusted. The only facts required of each
integer row are its length and its zero sum. A proof of optimality
replays the entire necessary-condition search from the empty prefix.
"""

from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path

from cheb_power_check import fixed_bin, roots, sample_score, samples, trials
from countcuts_check import binary_log
from verify import integer, read, require


def parameters(spec):
    require(type(spec) is list and len(spec) == 3, "expected [m,p,d]")
    m, p, d = [integer(x) for x in spec]
    require(2 <= m <= 192 and p > 0, "need 2 <= m <= 192 and p positive")
    require(0 <= d < m * p and (m * p - d) % 2 == 0, "infeasible loads")
    return m, p, d


def representative(w, d):
    if w > tuple(reversed(w)):
        return False
    if d:
        return True
    return all(w <= tuple(-u for u in c) for c in (w, reversed(w)))


def assignment(s, m, p, d):
    require(type(s) is list and len(s) == m, "wrong split length")
    for u in s:
        require(abs(integer(u)) <= p and (u - p) % 2 == 0, "invalid root count")
    require(sum(s) == d, "degree mismatch")
    return tuple(s)


def bracket(low, high, ticks, digits=48):
    """Enclose K from integer bounds on 2 log_2 K in units of 2^(-ticks)."""
    require(low <= high and high >= 0, "inconsistent log prices")
    base = 1 << digits
    offset = digits << ticks
    require((high >> (ticks + 1)) < 100000, "too many output digits")
    upper = base << ((high >> (ticks + 1)) + 1)

    def locate(test):
        a, b = base, upper
        if test(a):
            return a
        while not test(b):
            b *= 2
        while b - a > 1:
            j = (a + b) // 2
            if test(j):
                b = j
            else:
                a = j
        return b

    lo = locate(lambda x: 2 * (binary_log(x, ticks) + 2 - offset) > low)
    hi = locate(lambda x: 2 * (binary_log(x, ticks) - offset) >= high)
    return Fraction(max(base, lo - 1), base), Fraction(hi, base)


def fixed(doc, spec):
    """Bind the degree data, algebraic roots and two continuous maxima."""
    m, p, d = parameters(spec)
    require(doc["format"] == "pqsp-prescribed-1", "unknown proof format")
    require(parameters(doc["input"]) == (m, p, d), "different requested polynomial")
    require(
        type(doc["cuts"]) is list
        and all(type(item) is list and len(item) == 3 for item in doc["cuts"]),
        "invalid comparison list",
    )
    w = assignment(doc["best"], m, p, d)
    ticks = integer(doc["ticks"], 64)
    bits = integer(doc["bits"], ticks)
    c = doc["centers"]
    roots(m, c, bits)
    points = doc["peaks"]
    require(type(points) is list and len(points) == 2, "need two peak lists")
    a, b = fixed_bin(c, p, [p + u for u in w], points[0], bits, ticks)
    e, f = fixed_bin(c, p, [p - u for u in w], points[1], bits, ticks)
    return w, max(0, a + e), b + f


def directions(rows, m, p, d, forms, cap):
    """Construct the exact scalar inequalities and their combinations.

    Row i has a coefficient for every column except the last, whose
    multiplicity is determined by the degree constraint. Its unchosen
    suffix terms can shift the value by at most the stated radius.
    """
    n = len(rows)
    require(type(forms) is list and len(forms) == m - 1, "wrong direction count")
    forms = [tuple(map(integer, v)) for v in forms if type(v) is list]
    require(len(forms) == m - 1, "bad form")
    require(all(len(v) == n and sum(v) == 0 for v in forms), "not a zero-sum form")
    width = cap - 2 * min(a for a, _ in rows)
    require(width >= 0, "inconsistent sample bound")
    gram = [[0] * n for _ in range(n)]
    errors = [0] * n
    info = []
    columns = list(zip(*(col for _, col in rows)))
    for i, v in enumerate(forms):
        products = [sum(t * x for t, x in zip(v, col)) for col in columns]
        coeff = [t - products[-1] for t in products[:-1]]
        radius = p * sum(abs(t) for t in coeff[i + 1 :])
        bound = width * sum(map(abs, v)) // 2 + radius
        require(coeff[i] != 0, "zero pivot")
        for j, row in enumerate(gram):
            errors[j] += abs(v[j]) * radius
            for k, a in enumerate(v):
                row[k] += v[j] * a
        # Pairwise differences of rows give further zero-sum forms.
        hurdles = []
        for j, row in enumerate(gram):
            hurdles.append(
                [
                    width * sum(abs(a - b) for a, b in zip(row, other)) // 2
                    + errors[j]
                    + errors[k]
                    for k, other in enumerate(gram)
                ]
            )
        info.append((coeff[:i], coeff[i], d * products[-1], bound, v, hurdles))
    return info


def leaf_lower(c, p, w, x, y, bits, ticks):
    out = (2 * (len(c) - 1) * p) << ticks
    for sign, t in ((1, x), (-1, y)):
        require(abs(integer(t)) <= 1 << bits, "sample outside interval")
        for center, z in zip(c, w):
            if p + sign * z:
                out += (p + sign * z) * (
                    binary_log(abs(t - center) - 1, ticks) - (bits << ticks)
                )
    return out


def check(doc, spec, limit=5000000, partial=False, exact=True):
    """Return a certified enclosing interval. Never trust a saved frontier."""
    m, p, d = parameters(spec)
    best, low, high = fixed(doc, spec)
    ticks, bits, c = doc["ticks"], doc["bits"], doc["centers"]
    result = {
        "stage": doc["stage"],
        "branches": 0,
        "leaves": 0,
        "cuts": 0,
        "winner": False,
    }
    if doc["stage"] == "open":
        require(partial, "partial search")
        result["bounds"] = bracket(low, high, ticks)
        return result
    require(doc["stage"] == "complete", "unknown search status")
    grid = doc["grid"]
    require(type(grid) is list and len(grid) == m + 1, "wrong sample count")
    rows = samples(c, grid, bits, ticks, p)
    rules = directions(rows, m, p, d, doc["directions"], high)
    other = high
    cuts = {}
    for item, x, y in doc["cuts"]:
        w = assignment(item, m, p, d)
        require(w != best and w not in cuts, "redundant comparison")
        cuts[w] = leaf_lower(c, p, w, x, y, bits, ticks)
    require(representative(best, d), "split should be in canonical order")
    found = False

    def visit(word, rest, lifted):
        nonlocal found, other
        i = len(word)
        if i == m - 1:
            w = word + (rest,)
            if not representative(w, d):
                return
            result["leaves"] += 1
            if w == best:
                found = True
                return
            bound = sample_score(rows, w)
            if bound < high:
                require(w in cuts, "missing comparison")
                result["cuts"] += 1
                bound = max(bound, cuts.pop(w))
            other = min(other, bound)
            return
        coeff, a, b, slack, v, hurdle = rules[i]
        b += sum(x * u for x, u in zip(coeff, word))
        if a < 0:
            a, b = -a, -b
        # |a*s + b| <= slack, and the remaining m-i-1 terms must sum to rest-s.
        left = (m - i - 1) * p
        start = max(-p, rest - left, -((slack + b) // a))
        stop = min(p, rest + left, (slack - b) // a)
        for z in range(start + ((p - start) % 2), stop + 1, 2):
            result["branches"] += 1
            require(result["branches"] <= limit, "reader branch budget")
            value = a * z + b
            if rules[i][1] < 0:
                value = -value
            y = [r + u * value for r, u in zip(lifted, v)]
            top, bottom = max(y), min(y)
            if top - bottom > hurdle[y.index(top)][y.index(bottom)]:
                continue
            if any(
                y[j] - y[k] > hurdle[j][k]
                for j in range(len(y))
                for k in range(len(y))
                if y[j] > y[k]
            ):
                continue
            visit(word + (z,), rest - z, y)

    visit((), d, [0] * (m + 1))
    require(found and not cuts, "missing winning path or extraneous comparisons")
    result["winner"] = other >= high
    require(result["winner"] or not exact, "only an interval for the optimum")
    result["bounds"] = bracket(max(0, min(low, other)), high, ticks)
    # Two exact coincidences for the stated ceiling rule. The cubic identity
    # has norms 3 and 1. The equal split has cost 1 by the product bound.
    if (m, p, d) == (3, 1, 1) and best == (1, -1, 1) and result["winner"]:
        result["bounds"] = (Fraction(3),) * 2
    if not any(best) and result["winner"]:
        result["bounds"] = (Fraction(1),) * 2
    return result


def report(result):
    lo, hi = result["bounds"]
    description = (
        "candidate"
        if result["stage"] == "open"
        else ("minimizer" if result["winner"] else "minimum enclosed")
    )
    print(
        description,
        "K from",
        lo,
        "to",
        hi,
        "trial ceiling from",
        trials(lo),
        "to",
        trials(hi),
        "branches",
        result["branches"],
        "leaves",
        result["leaves"],
        "extra comparisons",
        result["cuts"],
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--limit", type=int, default=5000000)
    parser.add_argument("--interval", action="store_true")
    args = parser.parse_args()
    report(
        check(
            read(args.proof),
            read(args.input),
            limit=args.limit,
            exact=not args.interval,
        )
    )
