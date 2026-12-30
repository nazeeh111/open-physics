"""Cross-check asymptotic coefficients, the signed cutoff and ordered inverses."""

import json
from fractions import Fraction as F
from random import Random

from four_check import HERE, NEAR, UNIT, cases, log_bounds, need, verify


def ln(x):
    return tuple(F(v, UNIT) for v in log_bounds(x))


def root_box():
    lo, hi = F(1, 4), F(1, 3)
    for _ in range(164):
        mid = (lo + hi) / 2
        a, b = ln(mid)
        if a + 1 + mid > 0:
            hi = mid
        elif b + 1 + mid < 0:
            lo = mid
        else:
            raise ArithmeticError("insufficient precision")
    need(ln(lo)[1] + 1 + lo < 0 < ln(hi)[0] + 1 + hi, "bad d bracket")
    return lo, hi


def combo(terms):
    bounds = [sorted([c * u, c * v]) for c, (u, v) in terms]
    return tuple(sum(t[i] for t in bounds) for i in (0, 1))


def coefficients():
    d = root_box()
    raw = json.loads((HERE / "points.json").read_text(encoding="utf8"))
    worst = F(0)
    widest = F(0)
    for args, entry in zip(cases(), raw, strict=True):
        k, q, r, s = args
        need(entry[:-1] == list(args), "wrong row")
        lo, hi, err = verify(*args, entry[-1])
        a, b = F(r, k), F(s, k)
        p, t = a + b, a - b
        c, g = 1 - p, a * (1 - t)
        L = ln(F(2 * q))
        shifted = tuple(1 + u + v for u, v in zip(L, d, strict=True))
        terms = [
            (g + a * c * t / (2 * q), shifted),
            (-a * (1 - a) - a * a * c / (2 * q), ln(a)),
            (-a * b + a * b * c / (2 * q), ln(b)),
            (-g * p / (2 * q), (1, 1)),
        ]
        l, u = combo(terms)
        residual = q * q * max(hi - l, u - lo) / L[0] ** 2
        need(residual < 1, "series residual bound failed")
        worst = max(worst, residual)
        widest = max(widest, err)
        if k == 8 and (r, s) == (3, 1) and q >= 4096:
            base = combo([(g, shifted), (-a * (1 - a), ln(a)), (-a * b, ln(b))])
            x, y = k * q * (lo - base[1]), k * q * (hi - base[0])
            vals = [v / z for v in (x, y) for z in L]
            print(
                "k=8, q=",
                q,
                "floor and ceiling of scaled correction x 10^9:",
                min(vals) * 10**9 // 1,
                -((-max(vals) * 10**9) // 1),
            )
    print("Maximum q^2 |error| / L^2 <", ((10**6 * worst) // 1 + 1), "/10^6")
    print(
        "All positions within 10^-",
        len(str(widest.denominator // widest.numerator)) - 1,
        sep="",
    )


def negatives():
    key, nums = (4, 64, 2, 2), None
    raw = json.loads((HERE / "points.json").read_text(encoding="utf8"))
    for entry in raw:
        if entry[:-1] == list(key):
            nums = entry[-1]
    need(nums is not None, "case missing")
    bad = [
        [*nums, 1],
        [*nums[:2], True],
        nums[::-1],
        [nums[0], nums[0], nums[2]],
        [-NEAR, 0, NEAR],
        [nums[0], NEAR // 10, nums[2]],
        [nums[0], 1, nums[2]],
        [nums[0] + (NEAR >> 35), 0, nums[2]],
    ]
    for v in bad:
        try:
            verify(*key, v)
        except ValueError:
            continue
        raise ArithmeticError("bad proof accepted")
    print("Rejected", len(bad), "bad certificates")


def matrices():
    """Use arbitrary interlacing rational data, not necessarily actual peaks."""
    rand = Random(650313)
    count = 0
    for m in range(2, 9):
        for _ in range(20):
            data = sorted(F(v, 2000) for v in rand.sample(range(-1999, 2000), 2 * m - 1))
            z = data[::2]
            y = [F(-1), *data[1::2], F(1)]
            # M is the transpose of A in the endpoint comparison.
            M = [
                [(1 - x * x) / 2 * (1 / (x - y[j]) - 1 / (x - y[j + 1])) for j in range(m)]
                for x in z
            ]
            need(all(sum(r) == 1 for r in M), "wrong column sum")
            need(all(M[i][j] < 0 for i in range(m) for j in range(m) if i != j), "sign error")
            aug = [M[i] + [F(int(i == j)) for j in range(m)] for i in range(m)]
            for i in range(m):
                div = aug[i][i]
                aug[i] = [w / div for w in aug[i]]
                for j in range(m):
                    if i != j:
                        aug[j] = [
                            u - aug[j][i] * v for u, v in zip(aug[j], aug[i], strict=True)
                        ]
            inv = [r[m:] for r in aug]
            need(
                all(sum(r) == 1 and min(r) > 0 for r in inv),
                "inverse is not positive stochastic",
            )
            for j in range(1, m):
                tails = [sum(r[j:]) for r in inv]
                need(all(x < y for x, y in zip(tails, tails[1:])), "tail comparison")
                count += 1
    print("Exact increasing inverse tails", count)


if __name__ == "__main__":
    negatives()
    matrices()
    coefficients()
