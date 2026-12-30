"""Exact checks for the partial-release construction.

Uses Python 3.12 and only its standard library. Rational comparisons at
the contact points supplement the continuous inequalities in the proof.
"""

from fractions import Fraction as Q
from itertools import product
from math import isqrt
from random import Random

K = 2**16
A = 2048
ETA = Q(1, 10**6)
EPS = ETA / 100


def check(good, message):
    if not good:
        raise ArithmeticError(message)


def constants():
    geo = Q(128, K)
    z = Q(2, A) + Q(192, A - 2) / (1 - geo)
    check(z < Q(1, 10), "own charge")
    check(Q(1, A - 2) / (1 - Q(2, K)) < Q(2, 1000), "own shift")
    second = Q(A * A, K * K - 2)
    third = Q(A * A, K**3 - 2)
    check(second / 2 + third * 200 < Q(1, 1000), "same-level charges")
    check(third * 2 < Q(1, 10**6), "same-level shifts")
    check(Q(100, 81) * second < 1, "moved contribution")
    check(Q(A * A, K * K) == Q(1, 1024), "spacing")
    check(Q(9, 100) - Q(2, 1024) - Q(1, 32 * 1024) > Q(87, 1000), "left side")
    check(1 + Q(50 * 3, 1024) / (1 - Q(1, K * K)) < Q(6, 5), "oscillation factor")
    check(3 + Q(50 * 6, 1024) / (1 - Q(4, K * K)) < Q(34, 10), "move factor")
    check(Q(34, 10) / Q(87, 1000) < 50, "recursion")
    check(Q(38, 100) / Q(6, 5) >= Q(1, 4), "per-level residual")
    check(Q(34, 10) / Q(6, 5) <= 4, "per-level debit")
    q = 3 * ETA
    check(8 * 27 / (1 - q) < 220, "binomial error")
    check(128 * 9 * (Q(3) / (1 - q) + q / (1 - q) ** 2) < 4000, "slope")
    check(5000 * ETA**3 < EPS / 1000, "coincidence margin")
    for m in range(1, 1000):
        check((m + 1) * 2 ** (6 * m + 2) < 2 ** (20 * m), "touching residual")
    print("Rational coefficient margins and 999 touching residuals pass.")


def build(L):
    nodes = {1: (Q(0), Q(1, 2))}
    for v in range(1, 2**L):
        c, r = nodes[v]
        nodes[2 * v] = c - r, r / K
        nodes[2 * v + 1] = c + r, r / K
    return nodes


def tests(nodes, L):
    leaves = [nodes[v][0] for v in range(2**L, 2 ** (L + 1))]
    outer = [nodes[v][0] + sg * A * nodes[v][1] for v in range(2, 2**L) for sg in (-1, 1)]
    vals = sorted(leaves + outer)
    delta = nodes[2**L][1] / 2
    check(len(vals) < 3 * 2**L and vals[0] > -1 and vals[-1] < 1, "test size")
    check(min(y - x for x, y in zip(vals, vals[1:])) >= 3 * delta, "test spacing")
    return vals


def pieces(nodes, L, eta, x):
    allr = [Q(1), Q(1)]
    coeff2 = 1
    allerr = Q(0)
    deriv = Q(0)
    chosen = [[Q(1), Q(1)] for i in range(L)]
    for v in range(1, 2**L):
        c, r = nodes[v]
        d = v.bit_length() - 1
        p = L - d + 1
        a = x - c
        b = a - eta * r
        da = a * a + r * r
        db = b * b + r * r
        z = db / da - 1
        t = Q(1)
        derivative = Q(0)
        term = Q(1)
        for j in range(1, p + 1):
            term *= (Q(1, 4) - j + 1) / j
            t += term * z**j
            derivative += j * term * z ** (j - 1)
        check(t > 0 and abs(z) <= 3 * eta, "local ratio")
        rm = da**p
        rp = t * rm
        for k, w in enumerate((rp, rm)):
            allr[k] *= w
            chosen[d][k] *= w
        coeff2 *= da * db
        e = t**4 / (1 + z)
        # 1-1/e <= log(e) <= e-1, for e = exp(2 e_v).
        allerr += max(abs(e - 1), abs(1 - 1 / e)) / 2
        deriv += a / da - b / db + 2 * derivative / t * (2 * b * da - 2 * a * db) / da**2
    check(allerr <= 220 * eta**3, "local log errors")
    check(abs(deriv) <= 4000 * eta**3 / nodes[2**L][1], "aggregate slope")
    return allr, coeff2, deriv, chosen


def dyadic_height(Z, star, eps):
    # Choose height d with (d/target)^4 = d^4 Z, all arithmetic exact.
    top = 1 - eps / 8 if star else 1 - 7 * eps / 8
    w = top**4 / Z
    # The power-of-two scale estimated from the bit lengths can be
    # high by a factor of two. Keep the relative loss below eps/16.
    bits = max(100, eps.denominator.bit_length() + 5)
    exp = (w.numerator.bit_length() - w.denominator.bit_length()) // 4 - bits
    w /= Q(2) ** (4 * exp)
    value = Q(2) ** exp * isqrt(isqrt(w.numerator // w.denominator))
    lo, hi = (1 - eps / 4, 1) if star else (1 - eps, 1 - 3 * eps / 4)
    check(lo**4 < value**4 * Z < hi**4, "rational contact height")
    return value


def calibrate(m, eta):
    L = (m + 1).bit_length() - 1
    nodes = build(L)
    t = tests(nodes, L)
    eps = eta / 100
    leaf = 2**L
    center, r = nodes[leaf]
    slope = pieces(nodes, L, eta, center)[2]
    beta = -slope * r / 2
    check(slope + 2 * beta / r == 0 and abs(beta) <= 2000 * eta**3, "calibration")
    scores = {}
    for x in t:
        (rp, rm), qq, _, prefix = pieces(nodes, L, eta, x)
        qa = qb = Q(1)
        for v in range(1, m + 1):
            c0, r0 = nodes[v]
            da = (x - c0) ** 2 + r0**2
            db = (x - c0 - (eta * r0 if v < leaf else 0)) ** 2 + r0**2
            qa *= da
            qb *= db
            if v >= leaf:
                qq *= da * db
        check(qa * qb == qq, "core identity")
        xa = xb = Q(1)
        for j, (fa, fb) in enumerate(prefix):
            E = qa / qb * (xa / xb) ** 4
            check(max(abs(E - 1), abs(1 - 1 / E)) <= 15 * eta * (L - j), "partial signed log")
            xa *= fa
            xb *= fb
        check((xa, xb) == (rp, rm), "degree-order composition")
        u = x - center
        rp *= u * u + r * r + beta * r * u
        rm *= u * u + r * r
        ratio2 = qa / qb * (rp / rm) ** 4
        check(max(abs(ratio2 - 1), abs(1 - 1 / ratio2)) <= 10000 * eta**3, "full signed log")
        invfour = qq * (rp * rm) ** 4
        B0 = dyadic_height(invfour, x == center, eps)
        vf = B0**4 * invfour
        # Fourth powers of the two actual amplitude magnitudes.
        ff = B0**4 * qa**2 * rp**8
        gg = B0**4 * qb**2 * rm**8
        check(
            ff * gg == vf**2 and ff == vf * ratio2 and gg == vf / ratio2, "identity at contact"
        )
        scores[x] = ff, gg
    check(
        all(scores[center][j] == max(row[j] for row in scores.values()) for j in (0, 1)),
        "common test maximum",
    )
    return len(t)


def degree_tests():
    for L in range(1, 513):
        lo = 2**L - 1
        d = 2 + 2 * (3 * 2**L - L - 3)
        check(2 * d <= 12 * lo, "simultaneous release count")
        for h in range(L + 1):
            j = L - h
            threshold = 4 * ((h + 3) * 2**j - (L + 3)) + 4 * int(j == L)
            if h == 0:
                check(threshold == 2 * d, "terminal charge budget")
            else:
                nxt = threshold + 4 * 2**j * (L - j + 1) + 4 * int(h == 1)
                check(nxt <= 8 * 2**j * (h + 2), "next budget")
    print("All 131,840 prefixes at tree depths 1 through 512 pass.")


def lower_test():
    # Exercise the global scalar recurrence on many actual labelings.
    # Use dyadic log intervals obtained from a convergent series.
    random = Random(189)
    count = 0
    unit = 1 << 95

    def log_half(t):
        z = t.numerator.bit_length() - t.denominator.bit_length()
        u = t * Q(2) ** (-z)
        if u < 1:
            z -= 1
            u *= 2

        def series(w):
            q = (w - 1) / (w + 1)
            v = q
            s = Q(0)
            for j in range(35):
                s += v / (2 * j + 1)
                v *= q * q
            return s

        ans = series(u) + z * series(Q(2))
        lo = ans * unit // 1
        # |tail| <= (1+|z|)*9/8*3^-71 / 71
        check((1 + abs(z)) * 9 * unit < 8 * 71 * 3**71, "series remainder")
        return lo - 1, lo + 2

    for m in (3, 4, 5, 6, 7, 8, 9, 15):
        L = (m + 1).bit_length() - 1
        n = 2**L
        nodes = build(L)
        x = tests(nodes, L)
        val = []
        for t in x:
            row = []
            for v in range(1, m + 1):
                c, r = nodes[v]
                for k in (0, 1):
                    y = t - c - (k * ETA * r if v < n else 0)
                    row.append(log_half(y * y + r * r))
            val.append(row)
        # Adversarial probes include a root almost touching a marker.
        extra = [(x[0], Q(1, 2**130)), (x[-1], Q(1, 2**85)), (Q(3, 4), Q(1, 7))]
        aug = [[log_half((t - c) ** 2 + r * r) for c, r in extra] for t in x]
        if m <= 6:
            cases = product([-1, 1], repeat=2 * m)
        else:
            cases = (tuple(random.choice((-1, 1)) for _ in range(2 * m)) for _ in range(64))
        masks = (
            list(product([-1, 1], repeat=m))
            if m <= 8
            else [tuple(random.choice((-1, 1)) for _ in range(m)) for _ in range(128)]
        )
        sample = [tuple(z for sg in mask for z in (sg, -sg)) for mask in masks]
        sample.extend(cases)
        for signs in sample:
            needed = -sum(signs) // 2
            edits = [(k % 3, 1 if needed >= 0 else -1) for k in range(abs(needed))]
            if count % 5 == 2:
                edits += [(0, 1), (2, -1)]
            rows = []
            for i, row in enumerate(val):
                lo = sum(s * pair[int(s < 0)] for s, pair in zip(signs, row))
                hi = sum(s * pair[int(s > 0)] for s, pair in zip(signs, row))
                for k, s in edits:
                    lo += 2 * s * aug[i][k][int(s < 0)]
                    hi += 2 * s * aug[i][k][int(s > 0)]
                rows.append((lo, hi))
            omega = Q(max(a for a, b in rows) - min(b for a, b in rows), unit)
            if not edits:
                check(omega >= Q(4, 5) * ETA * L, "balanced weighted witnesses")
            charges = [0] * (2 * n)
            H = [Q(0)] * (2 * n)
            for i in range(2 * n - 1, 0, -1):
                a = signs[2 * i - 2] + signs[2 * i - 1] if i <= m else 0
                charges[i] = a + (charges[2 * i] + charges[2 * i + 1] if i < n else 0)
                H[i] = (
                    max(abs(charges[i]), H[2 * i] / 64, H[2 * i + 1] / 64)
                    if i < n
                    else Q(abs(a))
                )
                H[i] = Q(H[i])
            for j in range(1, L):
                h = L - j
                debit = len(edits) * 2**L * Q(1, 4**j)
                hv = sum(H[2**j : 2 ** (j + 1)]) / 2**j
                check(
                    Q(38, 100) * ETA * h + Q(87, 1000) * hv
                    <= Q(6, 5) * omega + Q(34, 10) * debit,
                    "averaged oscillation and charges",
                )
                check(hv <= 50 * (omega + debit), "charge budget")
                check(omega >= Q(1, 4) * ETA * h - 4 * debit, "oscillation")
            count += 1
    print("Dyadic signed-log checks", count, "assignments including perturbed test roots.")


if __name__ == "__main__":
    constants()
    degree_tests()
    seen = 0
    for m in (1, 2, 3, 4, 7, 8, 15):
        for eta in (ETA, Q(1, 2**24)):
            seen += calibrate(m, eta)
    print(
        "Exact calibrated contacts",
        seen,
        "including the differential and amplitude identities.",
    )
    tiny = sum(calibrate(3, Q(1, 2**k)) for k in (92, 120, 256))
    print("Additional small-separation contacts", tiny)
    lower_test()
