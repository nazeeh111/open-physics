"""Exact signed expansions for T_m^(2p) at cap mp/2, even m, odd p >= 7.

Build at m=2 and multiply every letter by m/2. The rational recurrence
is deliberately close to the proof in the article. The finite checks use
integer arrays throughout. No LP solver or numerical optimization.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, lcm

from verify import integer, require

K = 50


def chebyshev(n):
    """Integer coefficients, increasing powers."""
    f, g = [1], [0, 1]
    for _ in range(n):
        h = [0] + [2 * x for x in g]
        for i, x in enumerate(f):
            h[i] -= x
        f, g = g, h
    return f


def greedy(coeff, start, pairs, *, require_zero=False):
    """Eliminate successive even/odd coefficients with adjacent binomials."""
    a = list(coeff)
    out = defaultdict(int)
    top = len(a) - 1
    require(top % 2 == 0 and all(x == 0 for x in a[: 2 * start]), "array")
    for i in range(start, top // 2):
        u, v = a[2 * i : 2 * i + 2]
        require(u > 0 and 0 <= v <= (top - 2 * i) * u, "inadmissible pivot")
        l, b = divmod(v, u)
        for h, c in ((l, u - b), (l + 1, b)):
            if c:
                out[i, h] += c
                for j in range(h + 1):
                    a[2 * i + j] -= c * comb(h, j)
        require(a[2 * i] == a[2 * i + 1] == 0, "elimination")
    if require_zero:
        require(a[-1] == 0, "unused top coefficient at final stage")
    out[top // 2, 0] += a[-1]
    if top // 2 > pairs:
        # Replace the unplaceable last y^2 by (X-1)^2.
        r = top // 2 - 1
        v = out.pop((r + 1, 0))
        out[r, 0] += v
        out[r, 1] -= 2 * v
        out[r, 2] += v
    require(
        all(c >= 0 and i <= pairs and h + 2 * i <= top for (i, h), c in out.items()),
        "nonnegative terms",
    )
    return {k: v for k, v in out.items() if v}


def small(p):
    """Full residual multiplied by (p-1)*2^(p-1)."""
    q = p // 2
    scale = 4**q
    sign = (-1) ** q
    a = [
        (p - 1) * (scale * comb(p, i) - v) - p * (scale - sign) * comb(p - 1, i)
        for i, v in enumerate(chebyshev(p))
    ]
    a[0] += scale - p * sign
    require(a[-1] == 0, "leading coefficient")
    return greedy(a[:-1], 1, 2 * (q // 2)), (p - 1) * scale


def terminal():
    """Terminal polynomial X^101 + ... + X^2 + X/4 - H_101 minus reserves."""
    n = 2 * K + 1
    d = 1000 * 4**K
    a = [d * sum(comb(j, r) for j in range(2, n + 1)) for r in range(n + 1)]
    a[0] += d // 4
    a[1] += d // 4
    for r in range(0, K + 1, 2):
        a[0] -= 1000 * (r + 1)
        for j, c in enumerate(chebyshev(n - 2 * r)):
            a[j] -= 1000 * (r + 1) * c
    for i in range(K // 2 + 1):
        for j, c in enumerate((2, 3, 1)):
            a[2 * i + j] -= (d // 1000) * c
    require(a[-1] == 0, "terminal degree")
    return greedy(a[:-1], 0, K - 1, require_zero=True), d


def price(p):
    require(integer(p, 7) % 2 == 1, "odd power from seven")
    return (
        1
        + Q(2, (p - 1) * 2**p)
        + Q(4 * (7 * (p - 1) - (-1) ** (p // 2) * p), (p - 1) * 4**p)
    )


def finite():
    """The entire finite part of the constructive upper bound."""
    n = 0
    for p in range(7, 401, 2):
        terms, _ = small(p)
        n += len(terms)
    terms, _ = terminal()
    print(
        "Checked all 197 base powers,",
        n,
        "positive terms and",
        len(terms),
        "terminal terms.",
    )


def expansion(p):
    """A positive decomposition of F_p. Keys (i,a,w) describe y^(2i) X^a
    times the squared Chebyshev letters in w, whose unit is m.
    The signed reconstruction of T_m^(2p) uses only two extra letters.
    """
    require(integer(p, 7) % 2, "odd p required")
    if p < 401:
        table, d = small(p)
        return {(j, a, ()): v for (j, a), v in table.items()}, d

    q = p // 2
    scale = 4**q
    sign = (-1) ** q
    denominator = 1000 * (p - 1) * scale * lcm(*range(K + 1, q)) ** 2
    out = defaultdict(int)

    def book(j, a, v):
        if v:
            out[j, a, ()] += v

    c = [(a + 1) * scale + sign * p * (p - 2 - a) for a in range(p - 1)]
    c[0] = scale - p * sign + (p - 1)
    unit = denominator // ((p - 1) * scale)
    c = [t * unit for t in c]

    for j in range(1, q - K + 1):
        k = q - j
        n = 2 * k + 1
        require(len(c) == n + 1 and c[-1] == denominator, "wrong degree")
        if k == K:
            break
        unit = denominator // 4**k
        correction = defaultdict(int)
        if j == 1:
            for r in range(1, k + 1, 2):
                correction[n - 2 * r] += r + 1
        for r in range(0, k + 1, 2):
            ind = n - 2 * r
            w = (r + 1) * unit
            if ind == 1:
                book(j, 1, -w)
            else:
                correction[ind - 2] += 2 * (r + 1)
                correction[abs(ind - 4)] += r + 1
                book(j, 1, -8 * w)
                book(j, 2, 4 * w)
        # Expand the aggregate of all U-polynomials using backward recurrence.
        u = [0] * k
        for r, t in correction.items():
            if r <= k:
                out[j, 0, (r,)] += 2 * t * unit
            else:
                a = (r + 1) // 2
                out[j, 0, (a - 1, a)] += 8 * t * unit
                book(j, 1, -t * unit)
                u[a - 1] -= 2 * t
                u[a - 2] += 2 * t
        b, h = [], []
        for value in reversed(u):
            v = [value] + [2 * x for x in b]
            for i, w in enumerate(h):
                v[i] -= w
            b, h = v, b
        for i, w in enumerate(b):
            pos = j + i // 2
            book(pos, 1, w * unit * (-1) ** i)
            if i % 2:
                book(pos, 2, w * unit)
        # Reserve and reduce the top power of X.
        reserve = denominator // (5 * k * k)
        for i in (1, 2):
            c[i] -= reserve
            book(j, i, reserve)
        need = denominator
        new = []
        book(j, n - 1, denominator + c[n - 1])
        for i, v in enumerate(c[: n - 1]):
            require(v >= 0, "insufficient reserve")
            part = min(need, v)
            book(j, i, v - part)
            book(j, i + 1, part)
            need -= part
            new.append(denominator - need)
        require(need == 0, "insufficient supply")
        c = new
    t, d0 = terminal()
    require(denominator % d0 == 0, "terminal scale")
    pos = q - K
    for (i, a), v in t.items():
        book(pos + i, a, v * (denominator // d0))
    for i in range(K // 2 + 1):
        for a in (1, 2):
            book(pos + i, a, denominator // 1000)
    book(pos, 0, c[0])
    book(pos, 1, c[1] - denominator // 4)
    for a in range(2, 2 * K + 2):
        book(pos, a, c[a] - denominator)
    require(all(v >= 0 for v in out.values()), "negative term")
    return {k: v for k, v in out.items() if v}, denominator


def lists(m, p):
    """Yield two tuples of actual letters and a signed rational coefficient.

    Equal terms are permitted. Sampling can retain them separately. Use
    expansion() if a compact representation is preferable.
    """
    require(integer(m, 2) % 2 == 0, "even m needed")
    yield from emit(m, p, *expansion(p))


def emit(m, p, t, d):
    """Stream the terms of an already constructed expansion."""
    q = p // 2
    u = 4**q
    v = Q(p * (u - (-1) ** q), (p - 1) * u)
    inv = Q(1, 2**p)
    # Restore C*X^(p-1), -D and epsilon_p*T_p using the two top words.
    yield (m,) * q, (m,) * q, v / 2
    yield (), (), (1 - v + Q(1, u)) * inv
    yield (m * p // 2,), (), -8 * inv / u
    yield (m * p // 2,), (m * p // 2,), 8 * inv / u
    for (i, a, h), num in t.items():
        b = [[], []]
        for j, letter in enumerate(reversed(h)):
            b[j].append(letter)
        loads = list(map(sum, b))
        for many, size in ((i, 2), (a, 1)):
            for _ in range(many):
                side = int(loads[0] > loads[1])
                b[side].append(size)
                loads[side] += size
        require(max(map(sum, b)) <= q, "packing failed")
        yield (
            tuple(m * x for x in b[0]),
            tuple(m * x for x in b[1]),
            Q(num * 2**a, d * 2**p),
        )


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--show", nargs=2, type=int, metavar=("ORDER", "POWER"))
    pair = ap.parse_args().show
    if pair:
        total = Q(0)
        for left, right, c in lists(*pair):
            total += abs(c)
            print(c, left, right)
        require(total == price(pair[1]), "coefficient sum")
    else:
        finite()
