"""Enclose clustered product norms by log-concavity and fall back to subdivision."""

import itertools
from functools import lru_cache
from math import isqrt

from countcuts_check import binary_log
from packet_prices import continuous, endpoints
from profiles_check import trinomials
from verify import integer, require


def localize(types, bits, witnesses=None):
    require(integer(bits, 24) <= 512, "precision")
    n = sum(t[2] for t in types)
    grid = 1 << (bits + 3 * n.bit_length() + 6)
    polys = endpoints(trinomials(types), grid)
    scale = grid * grid << bits
    fallback = continuous(types, bits, witnesses=witnesses)

    def enclose(row):
        active = [(i, m, *polys[i]) for i, m in enumerate(row) if m]
        if not active:
            return 0, 0, 0
        cuts = {-grid, grid}
        trouble = {}
        for i, m, a, b, c in active:
            # (log q)'' <= 0 when (q')^2 >= 4ac-b^2.
            r = isqrt(4 * a * c - b * b) + 1
            x = types[i][0]
            j = 0 if 2 * abs(x) <= 1 else (1 if x > 0 else -1)
            l, h = trouble.get(j, (grid, -grid))
            trouble[j] = min(l, (-b - r) // (2 * a)), max(h, -((b - r) // (2 * a)))
        for l, h in trouble.values():
            cuts.update(x for x in (l, h) if -grid < x < grid)
        cuts = sorted(cuts)
        samples = set()
        omitted = []
        work = 0
        for l, h in itertools.pairwise(cuts):
            if not all(
                (2 * a * l + b) * (2 * a * h + b) > 0
                and min((2 * a * l + b) ** 2, (2 * a * h + b) ** 2) >= 4 * a * c - b * b
                for i, m, a, b, c in active
            ):
                omitted.append((l, h))
                continue
            x = (l + h) // 2
            k = 0
            while h - l > 1:
                k += 1
                work += 1
                lower = curvature = 0
                for i, m, a, b, c in active:
                    q = (a * x + b) * x + c
                    d = 2 * a * x + b
                    lower += m * d * scale // q
                    curvature += m * (d * d - 2 * a * q) * scale // (q * q)
                upper = lower + len(active)
                # Concavity controls all values in the remaining interval by
                # one tangent. ln(2) >= 1/2 gives the extra binary-log tick.
                if 2 * max(upper, -lower) * (h - l) <= grid * grid:
                    samples.add(x)
                    break
                require(lower >= 0 or upper <= 0, "ambiguous derivative")
                if lower >= 0:
                    l = x
                else:
                    h = x
                # Newton only proposes an integer probe. Protect progress by
                # periodic bisection and always use an interior point.
                y = x + (lower // curvature if curvature else 0)
                x = y if l < y < h and k % 8 else (l + h) // 2
            else:
                samples.update((l, h))
        best = None
        for x in sorted(samples):
            score = sum(
                m * binary_log((a * x + b) * x + c, bits) for i, m, a, b, c in active
            )
            if best is None or score > best:
                best = score
                if witnesses is not None:
                    witnesses[row] = x
        if best is None:
            return fallback(row)
        for l, h in omitted:
            upper = sum(
                m
                * (2 + binary_log(max((a * l + b) * l + c, (a * h + b) * h + c), bits))
                for i, m, a, b, c in active
            )
            if upper > best:
                return fallback(row)
        return best, best + 2 * sum(row) + 1, work

    return lru_cache(None)(enclose)
