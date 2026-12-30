"""Independent rational checks for one-bit information and the estimator.

Run python3 -BSO bit_tests.py. No image, downloaded data, or third-party code.
"""

from fractions import Fraction as Q
from itertools import product
from math import ceil, prod

from plain_estimator import estimate, safe_rounds, split, upper


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inventories(total, slots, ceiling):
    if total == 0:
        yield ()
    elif slots:
        for i in range(min(total, ceiling), 0, -1):
            for tail in inventories(total - i, slots - 1, i):
                yield (i, *tail)


def integer_model(q, k, denominator):
    """Scaled integer S, T/A and E from the elementary local effects."""
    n = 2 * q - 1
    d = denominator
    pos = [j**n * (d + j) ** 2 for j in range(d + 1)]
    neg = [j**n * (d - j) ** 2 for j in range(d + 1)]
    h = [(a * b) ** (k // 2) for a, b in zip(pos, neg, strict=True)]
    scale = (4 * d ** (n + 2)) ** k

    def law(masses):
        p = sum(pos[j] for j in masses)
        r = sum(neg[j] for j in masses)
        s = (p * r) ** (k // 2)
        w = sum(h[j] for j in masses)
        return s, w, s - w

    return law, scale


def merging():
    calls = checks = 0
    for d in (8, 12, 18, 24):
        for q, k in product((2, 3, 5, 9, 16), (2, 4, 6, 10)):
            law, _ = integer_model(q, k, d)
            for masses in inventories(d, 6, d):
                if len(masses) < 3:
                    continue
                calls += 1
                e = law(masses)[2]
                for i in range(1, len(masses)):
                    for j in range(i + 1, len(masses)):
                        other = [v for t, v in enumerate(masses) if t != i and t != j]
                        after = law(other + [masses[i] + masses[j]])[2]
                        require(after > e, "nonpositive gain")
                        checks += 1
    print("Positive merges", checks, "on", calls, "inputs")


def direct(q, k, masses):
    # Constant tuples reproduce the target. Sum over entry indices, including repeats.
    terms = []
    for sign in [1, -1] * (k // 2):
        terms.append([x * (x ** (q - 1) * (1 + sign * x) / 2) ** 2 for x in masses])
    s = w = Q(0)
    for word in product(range(len(masses)), repeat=k):
        weight = prod(t[i] for i, t in zip(word, terms, strict=True))
        s += weight
        if len(set(word)) == 1:
            w += weight
    return s, w, s - w


def model():
    tests = 0
    for q, k in product((2, 3, 8, 16), (2, 4)):
        law, den = integer_model(q, k, 12)
        for masses in inventories(12, 3, 12):
            scaled = law(masses)
            actual = direct(q, k, [Q(j, 12) for j in masses])
            require(all(v * den == u for v, u in zip(actual, scaled, strict=True)), "law")
            tests += 1
    print("Direct label sums", tests)


def two():
    checks = 0
    for q in range(2, 41):
        law, den = integer_model(q, 2, 256)
        n = 2 * q - 1
        mixed = Q(9, 128 * 4**n)
        peak = Q(n, n + 2) ** n / (2 * (n + 2)) ** 2
        require((peak < 2 * mixed) == (q == 2), "exception at q=2")
        require(law([128, 128])[0] == den * 2 * mixed, "success peak")
        last = mixed + 1
        for u in range(128, 257):
            t = Q(u * (256 - u), 256**2)
            e = t**n * (4 - 12 * t + 2 * t**2) / 16
            require(e < last and law([u, 256 - u])[2] == den * e, "nonmonotone curve")
            last = e
            checks += 1
    print("Two-level mixed curves", checks)


def near_threshold():
    # For the success law v of (1/2,1/2), bracket a matched state (1-s,s).
    q, k = 8, 2
    n = 2 * q - 1
    scale = (4 * q / Q(q - 1, q) ** (q - 1)) ** k
    lo = Q(3, 4 * 2**n)
    hi = lo * (1 + Q(1, n * n))
    v, target, maximum = direct(q, k, [Q(1, 2), Q(1, 2)])
    s0, _, e0 = direct(q, k, [1 - lo, lo])
    s1, _, e1 = direct(q, k, [1 - hi, hi])
    require(s0 < v < s1, "equal success IVT")
    require(0 < e0 < e1 < 2 * e0, "mixed bounds")
    eta = scale * (maximum - e0 / 2) / 2
    trials = ceil(2**20 * v / e0**2)
    successes = int(trials * v)
    require(abs(successes - trials * v) < 1, "confidence event")
    result = estimate(k, q, successes, trials, eta, Q(1, 16), d=2)
    require(result.branch == "equal split", "wrong estimator branch")
    require(abs(result.value - scale * target) < eta, "missed binary target")
    # The raw IVT interval only fixes the sign and scale. Tighten it
    # before checking the full target enclosure for the matched state.
    raw_lower = e0
    for _ in range(20):
        mid = (lo + hi) / 2
        sm, _, em = direct(q, k, [1 - mid, mid])
        if sm <= v:
            lo, s0, e0 = mid, sm, em
        else:
            hi, s1, e1 = mid, sm, em
    require(s0 <= v < s1, "lost success bracket")
    require(e1 - e0 < raw_lower / 10**6, "wide matched-target interval")
    print(
        "Initial lower endpoint shifted by at least",
        int(10**6 * (e0 - raw_lower) / raw_lower),
        "ppm after refinement",
    )
    for e in [e0, e1]:
        require(abs(result.value - scale * (v - e)) < eta, "missed second target")
    naive = estimate(k, q, successes, trials, eta, Q(1, 16))
    require(naive.value - scale * target > eta, "unbounded-rank contrast")
    require(0 < scale * maximum / 2 - eta < Q(1, 10**62), "resolution")
    print("Matched binary pair at distance below 1e-62 from unrestricted threshold")
    print("Trials in the constructed count test, digits", len(str(trials)))


def intervals():
    checks = informative = 0
    for q, k in product((2, 4, 8, 16, 24), (2, 4, 8)):
        a = 6
        eta, delta = Q(1, 100), Q(1, 20)
        multiplier = (4 * q / Q(q - 1, q) ** (q - 1)) ** k
        budget = safe_rounds(k, q, eta, delta)
        law, scale = integer_model(q, k, 64)
        for masses in ([64], [63, 1], [62, 1, 1], [40, 20, 4], [32, 32], [16] * 4):
            s, w, _ = law(masses)
            target = multiplier * w / scale
            s = Q(s, scale)
            for trials in (1, 17, 1000, budget):
                if not trials:
                    continue
                n_s = trials * s
                t0 = int(n_s)
                counts = {0, trials, t0, min(trials, t0 + 1), max(t0 - 1, 0)}
                for j in counts:
                    # Equivalent to |sqrt(J/N)-sqrt(S)| <= sqrt(a/N).
                    if max(0, j + n_s - a) ** 2 > 4 * j * n_s:
                        continue
                    result = estimate(k, q, j, trials, eta, delta)
                    lo, hi = result.interval
                    require(lo <= target <= hi, "invalid confidence bound")
                    if trials == budget:
                        require(result.narrow, "insufficient advertised budget")
                    if result.narrow:
                        require(abs(result.value - target) <= eta, "midpoint")
                        informative += 1
                    checks += 1
    print("Exact count checks", checks, "with", informative, "narrow intervals")


def invalid():
    cases = [
        (3, 8, 4, 6, "1/100", "1/20"),
        (4, 1, 4, 6, "1/100", "1/20"),
        (4, 8, 7, 6, "1/100", "1/20"),
        (4, 8, 0, 0, "1/100", "1/20"),
        (4, 8, 4, 6, 0.01, "1/20"),
        (4, 8, 4, 6, "1/100", "1/8"),
        (4, 8, 4, 6, "1/100", "1/20", 1),
    ]
    for datum in cases:
        try:
            estimate(*datum)
        except ValueError:
            continue
        raise ValueError("invalid request accepted")
    print("Rejected input cases", len(cases))


def endpoints():
    for v in (0, "0.0000", Q(0)):
        require(upper(2, 31, 3, v, 5, 100) == (Q(0), Q(0)), "finite zero")
        require(upper(2, 31, None, v, 5, 100) == (Q(0), None), "unbounded zero")
    expected = direct(16, 2, [Q(1, 3)] * 3)[:2]
    for mass in (1, "1.00", Q(1)):
        values = split(2, 31, 3, mass)
        require(all(type(x) is Q for x in values), "inexact rational")
        require(values == expected, "unit tail law")
    probes = [
        (upper, (2, 31, 2, -1, 5, 100)),
        (upper, (2, 31, 2, 2, 5, 100)),
        (upper, (2, 31, 1, 0, 5, 100)),
        (upper, (2, 31, 2, "1/2", 0, 100)),
        (upper, (2, 31, None, "0/0", 5, 100)),
        (split, (2, 31, 0, 1)),
        (split, (2, 31, 2, "1.01")),
        (split, (2, 31, 2, -1)),
        (split, (2, 31, 2, 1.0)),
    ]
    for helper, args in probes:
        try:
            helper(*args)
        except ValueError:
            continue
        raise ValueError("bad helper arguments accepted")
    print("Endpoint and split checks", 9, "invalid helper inputs rejected", len(probes))


if __name__ == "__main__":
    invalid()
    endpoints()
    model()
    merging()
    two()
    intervals()
    near_threshold()
