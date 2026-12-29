"""Integer and rational checks for the next term in the two-profile bound.

Run python3 -BSO fine_check.py beside many_check.py.
The extremum routine uses only integers and fractions.
"""

from fractions import Fraction as F

from many_check import rank_bound


def need(condition, *evidence):
    if not condition:
        raise ArithmeticError(*evidence)


def widths():
    windows = [
        (0, F(5, 11), F(26195, 15972), F(3849, 2156)),
        (0, F(11, 20), F(264911, 161700), F(5137, 2940)),
        (1, F(11, 20), F(880381, 538560), F(4558, 3465)),
        (1, F(3, 5), F(4421, 2700), F(3343, 3500)),
        (2, F(3, 5), F(268287, 164560), F(821, 1260)),
        (2, F(10, 11), F(6774, 4165), F(471, 1540)),
    ]
    for j, z, ratio, correction in windows:
        ratios = []
        errors = []
        for k in (5, *range(7, 36)):
            h = F(k * k // 4, k)
            G, B = [(k // 3, min(3, (k + 4) // 8)), (k // 3, 1), (0, 0)][j]
            value, _ = rank_bound(k, z, G, B)
            target = 23 * h / 14 - max(F(1, 1000), F(3, 28) - F(2, k))
            need(value <= target and target >= 13 * h / 8, k, z, value, target)
            ratios.append(value / h)
            errors.append(k * (value - 23 * h / 14 + F(3, 28)))
        need(max(ratios) == ratio and max(errors) == correction, j, z, max(ratios), max(errors))
        print(
            "Interval",
            j + 1,
            "endpoint",
            z,
            "maximum ratio",
            ratio,
            "maximum scaled correction",
            correction,
        )


def quadratics():
    # -a + b*x + c*x^2 <= (c + b^2/(4*a))*x^2.
    rows = [
        (F(5, 20328), F(1, 140), F(107, 56), F(6869, 3500)),
        (F(1, 224), F(3, 28), F(5, 8), F(71, 56)),
        (F(81, 35000), F(1, 9), F(5, 8), None),
    ]
    for a, b, c, bound in rows:
        value = c + b * b / (4 * a)
        need((not bound or value == bound) and value < 2, a, b, c, value)
    need(F(3, 28) + F(37, 10800) < F(1, 9))
    need(F(5, 8) + F(119, 100) + F(1, 56) < 2)
    need(F(9, 121) + F(1, 100) < F(1, 8))

    def Q(t):
        return (1 + (t + F(1, 2)) ** 2) / (16 * t)

    for l, r, answer in (
        (F(1, 50), F(1, 25), F(74905, 57344)),
        (F(1, 25), F(1, 14), F(106625, 57344)),
    ):
        slope = (Q(r) - Q(l)) / (r - l)
        bound = F(5, 8) + Q(l) + (F(1, 14) - l) * slope + (9 + slope) ** 2 / (4 * 1134)
        need(bound == answer < 2, l, r, bound)
    print("Large-width quadratic bounds passed")


def lower():
    odds = (53, 47, 45, 55, 45, 47, 53, 43, 49, 51, 41, 51, 49, 43)
    for k in range(19, 513):
        e = k % 2
        a = (19 * k + 7) // 28
        m = (k - 7 * e) // 2

        # Distances in units of 1/(14k), so the period is 8k.
        def distance(value, site, period):
            return min((value - site) % period, (site - value) % period)

        top = 0
        for i in range(k):
            u = 7 * i if i < a + e else 14 * (a + e)
            v = 7 * i if i < a - e else 14 * (a - e)
            fp = distance(u + 8 * m, 14 * (a - e), 8 * k)
            fq = distance(v, 14 * (a - e), 8 * k)
            need(fp + distance(u, 14 * (a + e), 8 * k) == 4 * k, k, i)
            top += u + v + fp - fq
        gap = 46 * (k * k // 4) - 3 * k - top
        w = F(a) - F(19 * k, 28)
        r = F(k % 7, 7)
        exact = 2 * w * w + w + F(89 * e, 56) + r * (1 - r) / 2
        need(gap == 28 * exact, k, gap, exact)
        if e:
            need(gap == odds[(k % 28) // 2], k, gap)
        else:
            need(gap <= 14, k, gap)
        need(gap < 56 and top > 44 * (k * k // 4), k, gap)
    print("Opposite phases and exact correction at all widths 19 through 512 passed")


if __name__ == "__main__":
    quadratics()
    lower()
    widths()
