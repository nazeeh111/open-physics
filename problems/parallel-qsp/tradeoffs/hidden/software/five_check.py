"""Check the two short-strip coupling constructions and their constants.

Run python3 -BSO five_check.py. No optimizer or norm code is imported.
The histories test geometry and integer masses. They need not all be
induced by actual row norms.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product

A, S, L = (0, 0), (1, 0), (2, 1)
counts = Counter()


def need(cond, *details):
    if not cond:
        raise ArithmeticError(details)


def bounds():
    """Enclose exp(x) by a Taylor polynomial with a geometric tail."""

    def exp(x):
        x = F(x)
        u = s = F(1)
        for j in range(1, 80):
            u *= x / j
            s += u
        return s, s + u * x / (80 - x)

    need(exp(F(5, 4))[1] < 4, exp(F(5, 4)))
    need(exp(F(32, 25))[0] * F(7, 25) > 1)
    need(exp(F(2, 3))[1] < 2 < exp(F(7, 10))[0])
    a = F(32, 25)
    need(2 * exp(1 + 2 * a)[1] < 80)
    need(2 * 160 * exp(F(3, 2) + a)[1] < 6000)
    need(2 * 12000 * exp(F(3, 2) + F(1, 150))[1] < 120000)
    need(2 * exp(1 + a)[1] < 22)
    need(2 * 44 * exp(F(3, 2))[1] < 400)
    need(exp(13)[0] > 240001)
    c = 1 / (2 * exp(1 + 3 * a)[1]) - F(1, 10000)
    need(exp(7)[0] > 1 + 2 / c)
    need(F(6545, 8400) > F(7, 9))
    need(F(7, 9) * F(12, 49) > F(3, 16))
    for k in range(2, 65):
        h = F((k // 2) * (k - k // 2), k * k)
        for j in range(k + 1):
            d = F(j, k)
            if d * (1 - d) > F(7, 9) * h:
                need(F(1, 4) < d < F(3, 4))
    q = 10**6  # e^64 > 2^64 > q and (log q + 2)/q is decreasing
    need(F(66, q) < F(1, 1000))
    need(F(2, 3) - F(1, 3 * q) - F(4, 1000) > 0)
    need(F(64, 3) - F(7, 10) - F(1, 12) - F(4, 3) - F(4, 3000) > 0)
    need((2 + F(1, 6 * 64)) * F(q, q - 2) < F(9, 4))
    scale = 1 + F(9, 4 * q)
    need(scale + scale**2 / 2000 + F(1, 3 * 64) < F(21, 20))
    need(F(6, 25) / (1 + F(21, 20 * q)) > F(239, 1000) > F(39 * 61, 10000))
    need(3 - F(61, 39) >= F(7, 5))
    need(F(28 * 2 * q, 5 * 9 * (q + 1)) > F(21, 20))
    counts["constant groups"] += 1


def split(row, site, amount, l, r):
    """Split the selected mass from site to l and r preserving its first coordinate."""
    if not amount:
        return
    need(row[site] >= amount > 0)
    row[site] -= amount
    t = F(site[0] - l[0], r[0] - l[0])
    need(0 < t < 1)
    row[l] += amount * (1 - t)
    row[r] += amount * t


def shape(mass, p, tie):
    y, x, z = p
    need(set(p) == set(mass))
    need((x[0] - y[0]) * (z[0] - y[0]) > 0)
    need(abs(x[0] - y[0]) < abs(z[0] - y[0]))
    v = tuple(a + b - c for a, b, c in zip(x, z, y, strict=True))
    keep = x if mass[x] > mass[z] or (tie and mass[x] == mass[z]) else z
    gone = x if keep == z else z
    b = mass[gone]
    nxt = {keep: mass[keep] - b, y: mass[y] + b, v: b}
    if not b:
        counts["zero transfers"] += 1
    if not nxt[keep]:
        counts["ties"] += 1
    # The two possible apices are y and v. The direction retained from
    # x-y before the flip determines which gives the strip continuation.
    strips = (y, x, v) if keep == x else (v, z, y)
    jumps = (v, x, y) if keep == x else (y, z, v)
    return nxt, strips, jumps, (v, keep, gone, b)


def check_flow(flow, old, new, ordered):
    """Check both marginals, conditional projection and optional stochastic order."""
    active = [i for i in (A, S, L) if old[i]]
    means = {}
    for i in active:
        need(sum(flow[i].values()) == old[i])
        need(all(v >= 0 for v in flow[i].values()))
        need(sum(z[0] * v for z, v in flow[i].items()) == i[0] * old[i])
        means[i] = sum(z[1] * v for z, v in flow[i].items()) / F(old[i])
    for j in new:
        need(sum(flow[i][j] for i in active) == new[j])
        if ordered:
            probs = [
                sum(v for a, v in flow[i].items() if a[0] >= j[0]) / F(old[i]) for i in active
            ]
            need(sorted(probs) == probs)
    k = sum(old.values())
    delta = {i: means[i] - i[1] for i in active}
    x = sum(max(d, 0) * old[i] for i, d in delta.items()) / F(k)
    h = F((k // 2) * (k - k // 2), k * k)
    need(sum(d * old[i] for i, d in delta.items()) == 0)
    return x, h, delta


def short(m, n, tie, exits):
    """Follow n strip flips, then if requested leave and follow the given path."""
    flow = {u: Counter({u: F(v)}) for u, v in m.items() if v}
    cell = (A, S, L)
    old = m
    steps = n if exits is None else n + len(exits)
    for k in range(steps):
        y, x, z = cell
        nxt, strip, jump, (v, keep, gone, b) = shape(m, cell, tie)
        if exits is None:
            # Take from the surviving middle origin first at both next extremes.
            if k == 0:
                p, first = b, keep
            for u in (x, z):
                remaining = F(b)
                for source in sorted(flow, key=lambda w: w != first):
                    f = flow[source]
                    used = min(remaining, f[u])
                    split(f, u, used, y, v)
                    remaining -= used
                need(remaining == 0)
        else:
            # Split all disappearing mass into its two nearest remaining levels.
            levels = sorted((*nxt, gone))
            j = levels.index(gone)
            for f in flow.values():
                split(f, gone, f[gone], levels[j - 1], levels[j + 1])
            total = sum(f[keep] for f in flow.values())
            loss = total - nxt[keep]
            need(0 <= loss <= total)
            if total:
                for f in flow.values():
                    split(f, keep, f[keep] * loss / total, y, v)
        m = nxt
        value, h, shift = check_flow(flow, old, m, exits is not None)
        if k + 1 < n:
            cell = strip
        elif k + 1 == n:
            cell = jump
        else:
            cell = strip if exits[k - n] else jump
    if exits is None:
        if n == 1:
            b = 0
        bound = max(F(p, 3), F(p + b, 4)) / sum(m.values())
        need(value <= bound <= F(1, 6))
        counts["simple histories"] += 1
    else:
        levels = sorted(m)
        for a, b in zip(levels, levels[1:]):
            need(F(1, 4) <= F(b[1] - a[1], b[0] - a[0]) <= F(1, 2))
        need(max(shift.values()) - min(shift.values()) <= F(3, 4))
        counts["ordered histories"] += 1
    need(value <= F(3, 4) * h)


def long_test(m, tie):
    n = sum(m.values())
    if not n < 4 * m[L] < 3 * n:
        return
    cell = (A, S, L)
    for k in range(1, 9):
        m, cell, _, (v, keep, gone, b) = shape(m, cell, tie)
        if k == 3:
            old = m
        if k == 8:
            departing = sorted((keep, gone), key=lambda u: u[1])
    for eps, lj in ((0, 1), (0, 2), (1, 1)):

        def coords(p, lj=lj, eps=eps):
            j = p[0] + (lj - 2) * p[1]
            return p[1] + eps * j, j, -p[1] - (eps + 1) * j

        low = [coords(p) for p in old if not p[1]]
        high = [coords(p) for p in old if p[1]]
        need(min(p[1] for p in high) - max(p[1] for p in low) >= 3)
        need(coords(departing[0])[1] <= min(p[1] for p in low))
        need(coords(departing[1])[1] >= max(p[1] for p in high))
        for level in (0, 1):
            for i in range(3):
                width = abs(coords(S)[i])
                if width:

                    def avg(tri, level=level, i=i, coords=coords):
                        return F(
                            sum(coords(p)[i] * v for p, v in tri.items() if p[1] == level),
                            sum(v for p, v in tri.items() if p[1] == level),
                        )

                    need(abs(avg(m) - avg(old)) > width)
        counts["slope order checks"] += 1


if __name__ == "__main__":
    bounds()
    for n in (2, 3, 4, 5, 7, 9):
        for a in range(n + 1):
            for b in range(n - a + 1):
                m = {A: n - a - b, S: a, L: b}
                for tie in (False, True):
                    long_test(m, tie)
                    for run in (1, 2):
                        short(m, run, tie, None)
                        for steps in (1, 2, 3):
                            # Force departure, then both options at every further flip.
                            for route in product((False, True), repeat=steps - 1):
                                short(m, run, tie, route + (False,))
    print(dict(counts))
