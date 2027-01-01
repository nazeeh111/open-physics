"""Exact certificate for arbitrarily many pure stabilizer blocks, each of size at most eight.

Standard-library only. Run with python3 -I -B graphs.py.
The integer bounds are scaled by S. Division rounds toward minus infinity.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import isqrt

T = Fraction(10127, 15000)


def permute(g, order):
    return tuple(
        sum(((g[i] >> j) & 1) << k for k, j in enumerate(order)) for i in order
    )


def complement(g, i):
    mask = g[i]
    return tuple(
        row ^ (mask ^ (1 << j)) if (mask >> j) & 1 else row for j, row in enumerate(g)
    )


@lru_cache(maxsize=32768)
def canonical(g):
    """Each return value is a relabelling. Only actual permutations can be merged."""

    def label(parts):
        while True:
            masks = [sum(1 << i for i in block) for block in parts]
            fresh = []
            for block in parts:
                cells = {}
                for i in block:
                    sig = tuple((g[i] & m).bit_count() for m in masks)
                    cells.setdefault(sig, []).append(i)
                fresh.extend(cells[key] for key in sorted(cells))
            if len(fresh) == len(parts):
                break
            parts = fresh
        for k, block in enumerate(parts):
            if len(block) <= 1:
                continue
            reps = []
            for i in block:
                if not any((g[i] ^ g[j]) in (0, (1 << i) ^ (1 << j)) for j in reps):
                    reps.append(i)
            if len(reps) > 1:
                return min(
                    label(
                        parts[:k] + [[i], [v for v in block if v != i]] + parts[k + 1 :]
                    )
                    for i in reps
                )
        return permute(g, [i for block in parts for i in block])

    return label([list(range(len(g)))])


def extend_graphs(graphs):
    n = len(graphs[0])
    seen = set()
    representatives = []
    for g in graphs:
        for mask in range(1 << n):
            h = tuple(row | (((mask >> i) & 1) << n) for i, row in enumerate(g)) + (
                mask,
            )
            h = canonical(h)
            if h in seen:
                continue
            representatives.append(h)
            seen.add(h)
            todo = [h]
            for graph in todo:
                for i in range(n + 1):
                    if graph[i].bit_count() < 2:
                        continue
                    other = canonical(complement(graph, i))
                    if other not in seen:
                        seen.add(other)
                        todo.append(other)
    return representatives, len(seen)


def transform(v):
    half = 1
    n = len(v)
    while half < n:
        for lo in range(0, n, 2 * half):
            for i in range(lo, lo + half):
                x, y = v[i], v[i + half]
                v[i], v[i + half] = x + y, x - y
        half *= 2
    return v


S = 1 << 45


def eighth_root(n):
    return isqrt(isqrt(isqrt(n)))


@lru_cache(maxsize=65536)
def factors(p, q):
    """Round the two likelihood envelopes at q/p upward in units of 1/S."""
    psi = S if q >= p else 1 + 8 * S * p // (7 * p + q)
    if q >= p:
        phi = 1 + eighth_root(S**8 * p // q)
    elif 7 * q >= p:
        phi = 1 + 2 * S * p // (p + q)
    else:
        phi = 1 + eighth_root((S // 4) ** 8 * 7**7 * p // q)
    return phi, psi


def cat(n, t):
    """Independent physical score for the two GHZ phases."""
    r, b = (1 + t) / 2, (1 - t) / 2
    p = [r ** (n - i.bit_count()) * b ** i.bit_count() for i in range(1 << n)]
    return sum((x - y) ** 2 / (4 * (x + y)) for x, y in zip(p, reversed(p))) + t ** (
        2 * n
    ) / (2 * (p[0] + p[-1]))


def modes(g, t, check_transitions=False):
    n = len(g)
    N = 1 << n
    pre = [t.numerator**j * t.denominator ** (n - j) for j in range(n + 1)]
    norm = N * pre[0]
    ax = [0]
    for row in g:
        ax.extend([x ^ row for x in ax])

    def signed(a):
        return transform([pre[(b | (z ^ a)).bit_count()] for b, z in enumerate(ax)])

    p = signed(0)
    assert sum(p) == norm and min(p) > 0
    out = {}
    maximum = 0
    envelope = 0
    for a in range(1, N):
        d = signed(a)
        lam = score = positive = negative = 0
        for i in range(N):
            num, den = d[i] ** 2, p[i] * norm
            lam += 1 + num * S // den
            if check_transitions:
                q = p[i ^ a]
                phi, psi = factors(p[i], q)
                score += 1 + num * S // ((p[i] + q) * norm)
                positive += 1 + num * phi // den
                negative += 1 + num * psi // den
        if check_transitions:
            envelope = max(envelope, positive, negative)
            assert 500 * envelope < 491 * S, (g, a, envelope)
            maximum = max(maximum, score)
            if 1000 * score >= 483 * S:
                exact = sum(
                    Fraction(u * u, (p[i] + p[i ^ a]) * norm) for i, u in enumerate(d)
                )
                assert exact <= cat(8, T), (g, a, exact)
                if n == 8 and g == (128,) * 7 + (127,) and a == 128:
                    assert exact == cat(8, T)

        if lam * 3 < S:
            out[a] = (lam, 0, 0)
            continue
        xi_min = xi_max = 0
        for i in range(N):
            j = i ^ a
            if i > j:
                continue
            root = isqrt(p[i] * p[j])
            numerator = 2 * d[i] * d[j] * S
            # Conservative lower bound on both signs of xi.
            xi_min += numerator // ((root + int(numerator >= 0)) * norm)
            xi_max += numerator // ((root + int(numerator < 0)) * norm) + 1
        out[a] = (lam, xi_min, xi_max)
    return out, maximum, envelope


def certificate(g, t, check_transitions=True):
    vals, top, envelope = modes(g, t, check_transitions)
    H = {0}
    for a, (lam, _, _) in vals.items():
        if 3 * lam > 2 * S:
            H |= {x ^ a for x in H}

    def positive_part(lam, xi):
        disc = 9 * xi**2 + 16 * S * S - 24 * S * lam
        if disc < 0:
            return []
        root = isqrt(disc)
        lo = max(0, (3 * xi - root + 1) // 2)
        hi = min(S, (3 * xi + root) // 2)
        return [lo, hi] if lo <= hi else []

    bounds = {}
    for a in H:
        if not a:
            continue
        lam, xi_min, xi_max = vals[a]
        if 3 * lam < S:
            bounds[a] = (-S, S)
            continue
        ends = positive_part(lam, xi_min) + [-x for x in positive_part(lam, -xi_max)]
        if not ends:
            raise ValueError(("empty interval", g, a, lam, xi_min))
        bounds[a] = (min(ends), max(ends))
    N = 1 << len(g)
    x = [0] * N
    x[0] = S
    for step in range(200):
        for a, (lo, hi) in bounds.items():
            x[a] = min(hi, max(lo, x[a]))
        prob = transform(x.copy())
        if min(prob) >= 0:
            break
        # Find a feasible mixture. Only the final exact tests below certify it.
        adjusted = transform([max(S // 100000, z) for z in prob])
        for a in bounds:
            x[a] = adjusted[a] * S // adjusted[0]
    prob = transform(x.copy())
    assert min(prob) >= 0, (g, "negative Walsh coefficient", min(prob))
    assert x[0] == S and max(map(abs, x)) <= S
    for a, (lam, xi_min, xi_max) in vals.items():
        b = x[a]
        if 3 * lam < S:
            continue
        assert (
            4 * S * S - b * b - 6 * S * lam + 3 * b * (xi_min if b >= 0 else xi_max)
            >= 0
        )
    return len(H), min(prob), step, top, envelope


def direct(g, t):
    """Cross-check the Fourier extraction using all actual physical errors."""
    n = len(g)
    N = 1 << n
    q = 3 * (1 - t) / 4
    val, _, _ = modes(g, t)
    for a in range(1, N):
        d, p = [Fraction(0)] * N, [Fraction(0)] * N
        for x in range(N):
            ax = sum(((row & x).bit_count() & 1) << i for i, row in enumerate(g))
            for z in range(N):
                w = (x | z).bit_count()
                prob = (q / 3) ** w * (1 - q) ** (n - w)
                p[ax ^ z] += prob
                d[ax ^ z] += (-1) ** ((x & a).bit_count() & 1) * prob
        actual = sum(u * u / v for u, v in zip(d, p))
        assert 0 < val[a][0] - actual * S <= N
        if 3 * val[a][0] < S:
            continue
        # Independent bounds on xi, with square roots enclosed at 100 bits.
        low = high = 0
        for i in range(N):
            j = i ^ a
            w = p[i] * p[j]
            r = isqrt((w.numerator << 200) // w.denominator)
            num = d[i] * d[j] * (1 << 100)
            low += num / (r + int(num >= 0))
            high += num / (r + int(num < 0))
        assert val[a][1] <= low * S <= high * S <= val[a][2]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    limit = 8
    graphs = [()]
    expected = [
        (1, 1),
        (2, 2),
        (3, 4),
        (6, 11),
        (11, 34),
        (26, 156),
        (59, 1044),
        (182, 12346),
    ]
    for n in range(1, limit + 1):
        graphs, reached = extend_graphs(graphs)
        if n <= 8:
            assert (len(graphs), reached) == expected[n - 1]
        if n <= 4:
            for g in graphs:
                assert all(
                    canonical(permute(g, perm)) == canonical(g)
                    for perm in permutations(range(n))
                )
                direct(g, T)
        result = [certificate(g, T) for g in graphs]
        print(
            n,
            "representatives",
            len(result),
            "unlabelled graphs",
            reached,
            "nontrivial",
            sum(item[0] > 1 for item in result),
            "largest span",
            max(item[0] for item in result),
            "minimum Walsh numerator",
            min(item[1] for item in result),
            "adjusted mixtures",
            sum(item[2] > 0 for item in result),
            "score upper",
            max(item[3] for item in result) / S,
            "envelope upper",
            max(item[4] for item in result) / S,
            flush=True,
        )
    c = cat(8, T)
    assert Fraction(4839224639202, 10**13) < c < Fraction(4839224639203, 10**13)
    assert Fraction(491, 500) ** 2 / 2 < c
    assert c < (2 * Fraction(847823, 10**6) - 1) ** 2
    print("Eight-site GHZ score", float(c))
    # At t=0.8 even one uncoded qubit must fail.
    try:
        certificate((0,), Fraction(4, 5), False)
    except ValueError:
        print("Higher multiplier negative control rejected.")
    else:
        raise AssertionError("Higher multiplier unexpectedly passed")
