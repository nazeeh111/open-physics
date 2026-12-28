"""Verify an optimal two-bin split of T_m(x)^(2p) by integer inequalities."""

from argparse import ArgumentParser
from fractions import Fraction
from math import ceil
from pathlib import Path

from countcuts_check import binary_log
from verify import integer, read, require


def parameters(pair):
    require(type(pair) is list and len(pair) == 2, "expected [m,p]")
    m, p = pair
    require(integer(m, 2) % 2 == 0, "m must be even and at least two")
    return m, integer(p, 1)


def roots(m, centers, bits):
    """Exactly one zero in each ((c-1)/B,(c+1)/B)."""
    B = 1 << integer(bits, 32)
    require(type(centers) is list and len(centers) == m, "wrong root count")

    def value(x):
        a, b = 1, x
        for _ in range(m - 1):
            a, b = b, 2 * x * b - (a << (2 * bits))
        return b

    high = B
    for c in centers:
        integer(c)
        require(-B < c - 1 < c + 1 < high, "overlapping root brackets")
        require(value(c - 1) * value(c + 1) < 0, "unproved root")
        high = c - 1
    return B


def difference(word, m, p):
    require(type(word) is list and len(word) == m, "wrong word length")
    for s in word:
        require(abs(integer(s)) <= p and (p + s) % 2 == 0, "invalid multiplicity")
    require(sum(word) == 0, "degrees do not balance")
    return tuple(word)


def fixed_bin(c, p, weights, witnesses, bits, ticks):
    """Bounds for log2 of one squared norm, in units of 2^(-ticks)."""
    m, B = len(c), 1 << bits
    constant = ((m - 1) * p) << ticks
    active = [(z, e) for z, e in zip(c, weights) if e > 0]
    require(
        type(witnesses) is list and len(witnesses) == len(active) + 1,
        "one point required per gap",
    )
    lo, hi = [], []
    for i, x in enumerate(witnesses):
        integer(x)
        if i == 0:
            require(x == B, "missing right endpoint")
        elif i == len(active):
            require(x == -B, "missing left endpoint")
        else:
            require(active[i][0] + 1 < x < active[i - 1][0] - 1, "sample in wrong gap")
        low = high = constant
        slope_lo = slope_hi = 0
        for z, e in active:
            diff = x - z
            low += e * (binary_log(abs(diff) - 1, ticks) - (bits << ticks))
            high += e * (binary_log(abs(diff) + 1, ticks) + 2 - (bits << ticks))
            num = (e * B) << ticks
            slope_lo += num // (diff + 1)
            slope_hi -= (-num) // (diff - 1)
        if 0 < i < len(active):
            # Log concavity on the gap and 2 / ln(2) < 3.
            high += 3 * max(abs(slope_lo), abs(slope_hi))
        lo.append(low)
        hi.append(high)
    return max(lo), max(hi)


def all_words(m, p, limit):
    """Build from the last endpoint. The producer starts at the first."""
    word = [0] * m
    nodes = 0

    def fill(j, residual):
        nonlocal nodes
        nodes += 1
        require(nodes <= limit, "search node limit exceeded")
        if j == 0:
            if residual == 1 and abs(1 + word[1]) <= 2:
                word[0] = 1
                w = tuple(word)
                if w <= tuple(t * w[-1] for t in reversed(w)):
                    yield w
            return
        choices = (-1, 1) if j == m - 1 else (k - word[j + 1] for k in (-2, 0, 2))
        for v in choices:
            if abs(v) > p or abs(residual - v - 1) > (j - 1) * p:
                continue
            word[j] = v
            yield from fill(j - 1, residual - v)

    yield from fill(m - 1, 0)


def samples(c, grid, bits, ticks, p):
    rows = []
    for x in grid:
        require(abs(integer(x)) <= 1 << bits, "sample outside the interval")
        logs = tuple(binary_log(abs(x - z) - 1, ticks) - (bits << ticks) for z in c)
        rows.append(((((len(c) - 1) * p) << ticks) + p * sum(logs), logs))
    return rows


def sample_score(rows, s):
    left = right = None
    for base, logs in rows:
        change = sum(a * b for a, b in zip(s, logs))
        left = base + change if left is None else max(left, base + change)
        right = base - change if right is None else max(right, base - change)
    return left + right


def cost_interval(lo, hi, ticks, precision=45):
    """Invert integer bounds for 2 log2 K using monotonicity."""
    require(0 <= lo <= hi, "invalid log interval")
    base = 1 << precision
    offset = precision << ticks

    def below(t):
        return 2 * (binary_log(t, ticks) + 2 - offset) <= lo

    def above(t):
        return 2 * (binary_log(t, ticks) - offset) >= hi

    def find(cond):
        a, b = base, 8 * base
        require(not cond(a) and cond(b), "unexpected cost range")
        while b > a + 1:
            k = (a + b) // 2
            if cond(k):
                b = k
            else:
                a = k
        return b

    lower = find(lambda u: not below(u)) - 1 if below(base) else base
    return Fraction(lower, base), Fraction(find(above), base)


def check(doc, expected, limit=5000000, allow_seed=False):
    m, p = parameters(expected)
    require(doc["format"] == "pqsp-chebyshev-power-1", "wrong format")
    require(parameters(doc["input"]) == (m, p), "input mismatch")
    s = difference(doc["best"], m, p)
    if p % 2 == 0:
        require(
            doc["stage"] == "equal" and all(v == 0 for v in s),
            "identical split required",
        )
        return {"stage": "equal", "bounds": (Fraction(1),) * 2, "legal": 0, "cuts": 0}
    ticks = integer(doc["ticks"], 64)
    bits = integer(doc["bits"], ticks)
    c = doc["centers"]
    roots(m, c, bits)
    norms = doc["peaks"]
    require(type(norms) is list and len(norms) == 2, "both factors required")
    a, b = fixed_bin(c, p, [p + v for v in s], norms[0], bits, ticks)
    g, h = fixed_bin(c, p, [p - v for v in s], norms[1], bits, ticks)
    bound = cost_interval(max(0, a + g), b + h, ticks, min(45, ticks // 2))
    result = {"bounds": bound, "stage": doc["stage"], "legal": 0, "cuts": 0}
    if doc["stage"] == "seed":
        require(allow_seed, "unproved candidate")
        return result
    if doc["stage"] == "triangle":
        require(p >= 36 * m**4, "threshold not met")
        for i in range(m // 2):
            require(
                s[i] == (-1) ** i * (2 * i + 1) and s[-i - 1] == -s[i],
                "not the proved assignment",
            )
        return result
    require(doc["stage"] == "searched", "unknown stage")
    require(m <= 30, "search reader supports m <= 30")
    grid = doc["grid"]
    require(type(grid) is list and len(grid) == m + 1, "invalid grid")
    rows = samples(c, grid, bits, ticks, p)
    cuts = {}
    for item, x, y in doc["cuts"]:
        w = difference(item, m, p)
        require(w not in cuts, "duplicate competitor")
        cuts[w] = (x, y)
    found = False
    for w in all_words(m, p, limit):
        result["legal"] += 1
        if w == s:
            found = True
            continue
        if sample_score(rows, w) >= b + h:
            continue
        require(w in cuts, "missing lower witness")
        x, y = cuts.pop(w)
        result["cuts"] += 1
        # A zero may be absent from the tested bin. Discard that term
        # before evaluating logs, including at the omitted root itself.
        lower = (2 * (m - 1) * p) << ticks
        for sign, t in ((1, x), (-1, y)):
            require(abs(integer(t)) <= 1 << bits, "comparison outside interval")
            lower += sum(
                (p + sign * z) * (binary_log(abs(t - u) - 1, ticks) - (bits << ticks))
                for u, z in zip(c, w)
                if p + sign * z
            )
        require(lower >= b + h, "unresolved competitor")
    require(found and not cuts, "missing winner or unused lower witness")
    return result


def trials(bound):
    return ceil(73780 * bound**4)


def present(result):
    lo, hi = result["bounds"]
    print(
        result["stage"],
        "K in",
        lo,
        "to",
        hi,
        "direct trials",
        trials(lo),
        "to",
        trials(hi),
        "search representatives",
        result["legal"],
        "extra comparisons",
        result["cuts"],
    )


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("input", type=Path)
    a.add_argument("proof", type=Path)
    a.add_argument("--limit", type=int, default=5000000)
    args = a.parse_args()
    present(check(read(args.proof), read(args.input), args.limit))
