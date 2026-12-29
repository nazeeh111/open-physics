"""Recheck the theorem log and the finite formulas in Blind.lean.

Run with a freshly generated Blind.log beside this file. All arithmetic
in the independent finite tests is integral, with denominators cleared.
"""

import re
from itertools import product
from pathlib import Path

base = Path(__file__).resolve().parent


def require(condition, where):
    if not condition:
        raise ValueError(where)


def audit():
    source = (base / "Blind.lean").read_text()
    report = (base / "Blind.log").read_text().splitlines()
    names = re.findall(r"^theorem (\w+)", source, re.M)
    prints = re.findall(r"^#print axioms (\w+)", source, re.M)
    require(names and names == prints and len(set(names)) == len(names), "theorem list")
    require(
        not re.search(
            r"\b(?:sorry|admit|axiom|native_decide|nativeDecide|unsafe|set_option)\b", source
        ),
        "forbidden tactic or declaration",
    )
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    for name, line in zip(names, report, strict=True):
        prefix = "'Blind." + name + "' "
        if line == prefix + "does not depend on any axioms":
            continue
        match = re.fullmatch(re.escape(prefix) + r"depends on axioms: \[([^\]]+)\]", line)
        require(match and set(match[1].split(", ")) <= allowed, line)
    print(len(names), "theorem dependencies accepted")


def constants(k):
    n = (3 * k) // 2
    return (n + 1) ** 2 // 8, (k // 2 + 1) // 2


def witness(k):
    n = 3 * k // 2
    i = (n + 3) // 4
    a = 2 if k == 3 else k // 2
    return a, n + 1 - 2 * i - a


def choose(k, a, b):
    _, z = constants(k)
    center = (3 * k // 2 + 1 - 2 * k + a + b) // 2
    return max(0, b - z, min(z, b, center))


def prices(k, a, b, e):
    return (a + b) * (k - a - b + e), (k - a + b) * (a - e)


def canonical(k):
    for a in range(k + 1):
        for b in range(min(a, k - a) + 1):
            yield a, b


def minimax():
    pairs = 0
    choices = 0
    for k in range(2, 97):
        t, z = constants(k)
        worst = moves = 0
        require(9 * k * k <= 32 * t <= 9 * k * k + 12 * k + 4, k)
        require(k * k <= 32 * (t - k * k // 4), k)
        require((t == k * z) == (k in (2, 3, 6)), k)
        require(t == k * z or k * k <= 50 * (t - k * z), k)
        for a, b in canonical(k):
            pairs += 1
            e = choose(k, a, b)
            require(
                0 <= e <= b and max(e, b - e) <= z and max(prices(k, a, b, e)) <= t,
                (k, a, b, e),
            )
            scores = [max(prices(k, a, b, f)) for f in range(b + 1)]
            choices += len(scores)
            best = min(scores)
            worst = max(worst, best)
            moves = max(moves, min(max(f, b - f) for f in range(b + 1)))
            if (a, b) == witness(k):
                require(best == t, (k, a, b, scores))
            if (k, a, b) == (21, 8, 8):
                constrained = min(c for f, c in enumerate(scores) if max(f, b - f) <= z)
                require((best, constrained) == (126, 128), "pointwise distinction")
        require((worst, moves) == (t, z), k)
    print(pairs, "residue pairs and", choices, "overlaps at widths 2 through 96")


def plus(vec):
    return sum(max(x, 0) for x in vec)


def signed_lists():
    count = 0
    for k in range(2, 5):
        t, z = constants(k)
        lists = {}
        for row in product(range(-2, 3), repeat=k):
            lists.setdefault(sum(row), []).append(row)
        for a, b in canonical(k):
            for x, y in product(lists[a], lists[b]):
                count += 1
                p = [u + v for u, v in zip(x, y, strict=True)]
                m = [u - v for u, v in zip(x, y, strict=True)]
                odd = sum(n % 2 for n in p)
                e = max(0, min(b, (a + b - odd) // 2))
                high, low = prices(k, a, b, e)
                real_p = plus(k * n - a - b for n in p)
                real_m = plus(k * n - a + b for n in m)
                require(high <= real_p and low <= real_m, (x, y))
                if (a, b) == witness(k):
                    gain = max(
                        plus(
                            7 * (k * u - a) + s * 6 * (k * v - b)
                            for u, v in zip(x, y, strict=True)
                        )
                        for s in (-1, 1)
                    )
                    require(gain >= 6 * t, (x, y, "two signs"))
                if a == b == k // 2:
                    require(max(plus(n - 1 for n in p), plus(m)) >= z, (x, y, "overlap"))
    print(count, "pairs of signed lists with entries from -2 through 2 at widths 2 through 4")


def columns(k, a, b):
    """Undo complements and swaps after forming the canonical table."""
    r, s = a % k, b % k
    flip = r + s > k
    if flip:
        r, s = k - r, k - s
    swap = s > r
    if swap:
        r, s = s, r
    e = choose(k, r, s)
    for i in range(k):
        u = int(i < r)
        v = int(i < e or r <= i < r + s - e)
        if swap:
            u, v = v, u
        if flip:
            u, v = 1 - u, 1 - v
        yield a // k + u, b // k + v


def physical():
    count = 0
    tests = 0
    for k in range(2, 10):
        t, z = constants(k)
        for q in range(2, 8):
            for a in range(k * q + 1):
                for b in range(k * q - a + 1):
                    c = k * q - a - b
                    if c < max(a, b):
                        continue
                    count += 1
                    rows = tuple(columns(k, a, b))
                    require(sum(x for x, y in rows) == a and sum(y for x, y in rows) == b, rows)
                    for x, y in rows:
                        require(
                            min(x, y, q - x - y) >= 0
                            and abs(k * x - a) < k
                            and abs(k * y - b) < k
                            and abs(k * (q - x - y) - c) < 2 * k,
                            (k, q, a, b, c, x, y),
                        )
                    for sign in (-1, 1):
                        total = a + sign * b
                        w = [x + sign * y for x, y in rows]
                        require(plus(k * v - total for v in w) <= t, (k, q, a, b, sign))
                        lo, r = divmod(total, k)
                        # The competitor attains the integer optimum of the bare hinge.
                        for slope, extra in ((5, 11), (-5, -11)):
                            offset = -slope * (lo + (slope > 0))
                            bare = plus(offset + slope * v for v in w)
                            best = (k - r) * max(0, offset + slope * lo) + r * max(
                                0, offset + slope * (lo + 1)
                            )
                            require(bare <= best + z * abs(slope), (w, offset, slope))
                            # The other column has its full inventory in one position.
                            own = plus(
                                k * (offset + slope * (x + sign * y)) + extra * (k * y - b)
                                for x, y in rows
                            )
                            alt = plus(
                                k * (offset + slope * (lo + int(i < r)))
                                + extra * (k * b * int(i == 0) - b)
                                for i in range(k)
                            )
                            require(
                                own - alt <= k * (z * abs(slope) + 2 * b * abs(extra)),
                                (rows, sign, slope),
                            )
                            tests += 1
    print(count, "physical tables and", tests, "hinge comparisons")


def comparator():
    count = 0
    for k in range(2, 65):
        a, b = witness(k)
        for sign in (-1, 1):
            c = a + sign * b
            w = [int(i < c) for i in range(k)]
            # B=p/d. Form the unshifted real target on denominator k*d.
            for p, d in ((0, 1), (1, 4), (73, 7), (35, 3)):
                floors = [(d * a - p * (k * n - c)) // (k * d) for n in w]
                needed = a - sum(floors)
                x = [v + int(i < needed) for i, v in enumerate(floors)]
                y = [sign * (n - v) for n, v in zip(w, x, strict=True)]
                require(sum(x) == a and sum(y) == b, (k, sign, p, d))
                m = (p + d - 1) // d + 2
                for u, v in zip(x, y, strict=True):
                    signal = (p + d) * (k * u - a) + sign * p * (k * v - b)
                    require(
                        abs(signal) <= k * d and d * max(abs(u), abs(v)) <= p + 2 * d,
                        (k, sign, p, d, u, v),
                    )
                    require(min(m + u, m + v, 2 * m - u - v) >= 0, (k, sign, p, d, u, v))
                count += 1
    print(count, "signed comparator constructions with rational slopes")


if __name__ == "__main__":
    audit()
    minimax()
    signed_lists()
    physical()
    comparator()
