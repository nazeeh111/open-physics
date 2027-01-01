"""Exact compressed checks for the effective complex-root argument.
Run with python3 -BSO zoom.py, no manuscript code imported.
"""

from collections import Counter
from fractions import Fraction as Q

checks = Counter()


def test(condition, key):
    if not condition:
        raise RuntimeError(key)
    checks[key] += 1


def mons(count):
    j = 0
    while count > 0:
        for u in range(j + 1):
            if count == 0:
                return
            yield j - u, u
            count -= 1
        j += 1


def kernel(rows):
    """Exact nonzero right-null vector for a nonempty wide matrix."""
    n = len(rows[0])
    m = [a[:] for a in rows]
    pivots = []
    for j in range(n):
        r = len(pivots)
        pivot = next((i for i in range(r, len(m)) if m[i][j]), None)
        if pivot is None:
            continue
        m[r], m[pivot] = m[pivot], m[r]
        m[r] = [c / m[r][j] for c in m[r]]
        for i in range(len(m)):
            if i != r and m[i][j]:
                m[i] = [a - m[i][j] * b for a, b in zip(m[i], m[r])]
        pivots.append(j)
    j = next(i for i in range(n) if i not in pivots)
    v = [Q(0)] * n
    v[j] = 1
    for i, p in enumerate(pivots):
        v[p] = -m[i][j]
    test(
        all(not sum(a * b for a, b in zip(row, v)) for row in rows), "kernel relations"
    )
    return v


def rounding(points, total):
    n = len(points)
    a = [Q(total, n)] * n
    xy = [(b, b * b + c * c) for b, c in points]
    test(
        all(b * b + c * c < Q(1, 16) and b * b + c * c > 0 for b, c in points),
        "reciprocals in open disk",
    )
    while True:
        active = [i for i, v in enumerate(a) if abs(v) < 1]
        f = len(active)
        if not f:
            break
        test(f >= 2, "no singleton fraction")
        rows = [[xy[i][0] ** u * xy[i][1] ** v for i in active] for u, v in mons(f - 1)]
        v = kernel(rows)
        alpha = min(
            (1 - a[i]) / y if y > 0 else (-1 - a[i]) / y for i, y in zip(active, v) if y
        )
        for i, y in zip(active, v):
            a[i] += alpha * y
        test(
            sum(a) == total and max(map(abs, a)) <= 1, "exact intermediate signed count"
        )
    test(sum(a) == total and set(a) <= {-1, 1}, "exact final signs")
    # For the entire continuous (x,v) rectangle control each dropped
    # moment coefficient. This uses sup|x|=sup v=1, no point sampling.
    for order, (u, v) in enumerate(mons(45)):
        if order == 0:
            continue
        err = abs(sum((s - Q(total, n)) * b**u * d**v for s, (b, d) in zip(a, xy)))
        test(
            err <= 2 * min(n, order + 1) * Q(1, 4) ** u * Q(1, 16) ** v,
            "uniform moment majorant",
        )


for n in (1, 2, 3, 5, 8, 11, 14):
    for mode in range(3):
        points = []
        for i in range(n):
            j = i if mode == 0 else i % 3 if mode == 1 else i // 2
            b = Q((17 * j) % 31 - 15, 64)
            c = Q((j * j) % 9, 128)
            points.append((b, c))
        for s in sorted({-n, 2 - n, -n % 2, n - 2, n}):
            rounding(points, s)

# Integer status on removal, allowing both odd small split orientations.
for p in range(1, 15):
    for m in range(p):
        for u in range(m + 1):
            for s in range(2 * p, 2 * p + 6):
                if (s - p) % 2:
                    continue
                for old in range(-p - u, p + u + 1, 2):
                    for internal in range(-m + u, m - u + 1, 2):
                        degdiff = internal + old
                        if abs(degdiff) > 1:
                            continue
                        for small in (-1, 1) if u % 2 else (0,):
                            z = old - small
                            test(
                                abs(z) <= s and (z - s) % 2 == 0,
                                "feasible replacement count",
                            )
                            plus = (
                                (m - u + internal) // 2
                                + (u + small) // 2
                                + (s + z) // 2
                            )
                            test(
                                2 * plus - m - s == degdiff,
                                "restored parity and degrees",
                            )

# Reference bookkeeping in Saving. The temporary bounded root may
# meet an opposite partner or attach, so use both possible final signs.
for m in range(25):
    for s in range(1, 25):
        for ref in range(0, s + 1, 2):
            for load in range(-ref, ref + 1, 2):
                for temp in (-1, 1) if m % 2 else (0,):
                    residual = (s - ref) % 2
                    signed = min({residual, -residual}, key=lambda x: abs(x - temp))
                    test(
                        abs(signed - temp) <= 1 and (signed - temp - m - s) % 2 == 0,
                        "temporary zero and remote orientation",
                    )
                    test(
                        abs(load + signed) <= abs(load) + 1
                        and (s - load - signed) % 2 == 0,
                        "reference and leftover list",
                    )

# A lower bound log(a/b)>=2(a-b)/(a+b) for a>=b>0
# verifies all Taylor constants at once for D>=1. The ratio of the
# remainder bound to (1/2)e^-161D is at most 12 exp((322-4000/9)D).
test(Q(4000, 9) - 322 > 11, "uniform analytic remainder")
# log 2 + log(4/3) < 1: use e>sum_{j=0}^4 1/j!
test(Q(8, 3) < Q(65, 24), "single-root estimate at v=2")
# slopes of log(1+v) on v>=2 are at most 1/3, log(3)<2
test(5 < 16 * Q(3, 2) and Q(1, 3) < 16, "outside estimate for all v")

lengths = []
for power in (32, 100, 1024, 4096):
    R = 2**power
    for h in (1, 7, 110):
        for s in (2 * h * R * R, 2 * h * R * R + 1):
            for orient in (-1, 1):
                # The far roots are -orient*R. Genuine sites are at
                # orient, 0, 4*orient, 12*orient, and 2i*orient.
                for counts in ((1, 0, 0, 0, 0), (3, 7, 2, 3, 6), (0, 17, 21, 8, 2)):
                    m = sum(counts)
                    D0 = 1 + m + 25 * h
                    # D=D0+small by a positive log series at -5*orient.
                    U = 1 + m + Q(25 * s, 2 * R * R) / (1 - Q(5, R))
                    test(U < D0 + Q(1, 2000), "analytic count enclosed")
                    p = 2000 * D0 + (1 if s % 2 else 2)
                    test(
                        p >= 2000 * U and p - 2 <= 2000 * D0 and p % 2 == s % 2,
                        "exact surrogate degree",
                    )
                    lengths.append((m + s).bit_length())
                    emax = 32 * U * R / s
                    test(emax < Q(1, 10) and 2 * p <= s, "strong terminal compression")
                    u = m - counts[0]
                    test(
                        1 / emax - 1 > 4 and p >= u + 1,
                        "all genuine removals except endpoint",
                    )
                    # All admissible old removals satisfy |b-b1|<=2p.
                    # Thus any piece has >=(s-2p)/2 distant copies.
                    # Compare directly to x0=orient*(1-ell/2), with
                    # every compact distance >=ell/2. The far log gain
                    # per unit of v-1/2 beats every compact loss.
                    emin = Q(32 * D0 * R, s)
                    test(
                        emin * (s - 2 * p) / (2 * (R + 1)) > 2 * m,
                        "all real v outside, even worst sign",
                    )
                    test(abs(orient * R) > 12, "distant root")

# An explicit concentric block testing cancellation with tiny D.
# d>p leaves exactly G(t)=1+(t/5)^p. For the original degree,
# pair 2^d copies at each site and split the last copy by parity of
# its phase index. The remaining factors are 1 +/- (x/13)^(d/2).
for d in (4096, 8192, 12288):
    s = d * (2**d + 1)
    test((2**d + 1) * 5**d * 2000 < 13**d - 5**d, "D between 1 and 1+1/2000")
    p = 2002
    test(p % 2 == s % 2 == 0 and p < d, "explicit surrogate has correct parity")
    test(13 ** (d // 2) > 2**3000, "exact residual split oscillation base")
    lengths.append(s.bit_length())


def log_bounds(x):
    # Range reduction and positive series for 2 atanh(y).
    def series(y):
        q = y * y
        v = 2 * sum(y ** (2 * j + 1) / Q(2 * j + 1) for j in range(23))
        return v, v + 2 * y**47 / (47 * (1 - q))

    k = x.bit_length() - 1
    base = series(Q(1, 3))
    rem = series(Q(x - 2**k, x + 2**k))
    return tuple(k * a + b for a, b in zip(base, rem))


for R in (14, 64, 2**40, 2**620):
    for B in (5, 257, 65537):
        n = 1 + B * (1 + R * R)
        lb, ub = log_bounds(B)
        lo = Q(0)
        hi = Q(1)
        for it in range(35):
            a = (lo + hi) / 2
            y = 2 * a / (R * R + 1 + a * a)
            # log ratio=(n-1)*atanh(y). Use few terms even for huge n.
            left = (n - 1) * sum(y ** (2 * j + 1) / Q(2 * j + 1) for j in range(5))
            right = left + (n - 1) * y**11 / (11 * (1 - y * y))
            if left > ub:
                hi = a
            elif right < lb:
                lo = a
            else:
                raise ArithmeticError("uncertain branch")
        test(
            hi - lo == Q(1, 2**35) and 0 < lo < hi < 1 and n % 2 == 0,
            "lower calibration bracket",
        )
        test(Q(n - 1, 2 * (R * R + 4)) >= Q(B, 4), "full norm inequality")
        test(Q(n // 2, n - 1) > Q(1, 2), "forced square-root exponent")
        test(
            Q((n - 1) * (R * R - 1), 2 * (R * R + 1) ** 2) >= Q(B, 3),
            "quadratic disk lower",
        )
        test(Q(n - 1, (R + 2) ** 2) >= Q(B, 2), "effective count lower")
        print(
            "lower Rbits",
            R.bit_length(),
            "B",
            B,
            "a*2^35 in",
            int(lo * 2**35),
            int(hi * 2**35),
        )

print("largest degree (bits)", max(lengths))
for key in sorted(checks):
    print(checks[key], key)
