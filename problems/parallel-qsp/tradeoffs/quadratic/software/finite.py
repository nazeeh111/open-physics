"""Check the strict numerical bounds in Section 2 using exact rationals.

The monotonicity, choice of partners, signs and equality arguments are in
the proof. This script verifies the substitutions, including the convex
interpolation test at both ends of each indicated interval.
"""

from fractions import Fraction as Q
from math import prod

from support import S, constants, require


def projection(e, t, u):
    return 1 - (1 + e) * ((u - t) / (1 - t)) ** 2


def interpolate(e, low, high, nodes, bound):
    nodes = list(map(Q, nodes))
    weights = [abs(prod((1 - y) / (x - y) for y in nodes if y != x)) for x in nodes]
    result = []
    for t in (Q(low), Q(high)):
        heights = [projection(e, t, u) for u in nodes]
        require(min(heights) > 0, "negative interpolation height")
        value = sum(w / d for w, d in zip(weights, heights, strict=True))
        require(value < Q(bound), "interpolation constant")
        result.append(value)
    print(f"For t from {low} to {high}, the test gives less than {bound}.")


def roots():
    for m, lo, hi, c, k in [
        (2, ".2980358189", ".2980358191", "3.355301397608", 12),
        (3, ".3880974837", ".3880974838", "6.639239662064", 12),
    ]:
        data = constants(m)
        r, u, C = [data[key] for key in ("r", "u", "C")]
        require(r.inside(lo, hi), "root in claimed range")
        require(C.inside(Q(c), Q(c) + Q(1, 10**k)), "decimal expansion")
        v = 1 - u
        require((u - (m - 1) * v).lo > 0 and (v - u * r**m).lo > 0, "interior probe")
        mixed = (1 - r ** (m + 1)) ** 2 / (4 * (1 + r) * (1 + r**m))
        require(mixed.hi < r.lo, "mixed pair norm")
        require((r ** (m - 1)).hi < Q(".299" if m == 2 else ".151") * S, "margin")
        print(f"Degree {2 * (m + 1)}, r in {r}, sharp cost in {C}.")


def eight():
    e = Q(".151")
    require((1 - (1 + e) / 4) ** 2 > e, "two interior peaks")
    require(2 * Q(".39") ** 2 < (1 - e) * Q(".61") ** 2, "nearby endpoint")
    interpolate(e, "1/4", "2/5", ["0", "1/3", "4/5"], "6.57")
    interpolate(e, "2/5", "1/2", ["1/6", "1/2", "5/6"], "6.44")
    interpolate(e, "1/2", ".61", [".30", ".60", "7/8"], "6.49")
    k = Q(".872")
    require(projection(e, Q("1/4"), 0) > k, "near zero")
    require((1 - e) ** 2 > 4 * e, "balanced types")
    require(
        e / k**2 < Q(".199") and e / k < Q(".174") and e * Q(".199") < Q(".031"),
        "balanced endpoint bounds",
    )
    require(Q(".826") * Q(".969") / 4 > Q(".200"), "balanced midpoint")
    t, z = Q(".15"), Q(".77")
    require(projection(e, t, z) * Q(".54") * (z - Q(".23") * Q(".174")) > e, "large t")
    k = Q(".964")
    require(projection(e, t, 0) > k and e / k < Q(".157"), "small t")
    require(Q(".157") < (k * Q(".412")) ** 2 and e * Q(".412") < Q(".063"), "mixed ratio")
    u, v, b, a = map(Q, (".75", ".25", ".157", ".30"))
    require(a / k < Q(".312") and e * Q(".312") < Q(".048"), "smaller case")
    require(
        (u - v) * (u - v * b) * (u - v * a) * (v - u * Q(".048")) > Q(".312") * e, "small ratio"
    )
    require((4 - 2 * Q(".063") - t) * a * a > t, "positive real part")
    require(a * a < b < a, "ordered endpoint pair")
    require(
        (u - v * a) * (u - v * b / a) * u * (v - u * Q(".063")) > Q(".412") * e, "large ratio"
    )


def six():
    e = Q(".299")
    require(1 - (1 + e) / 4 > 2 * e, "symmetric interpolation")
    interpolate(e, ".15", "1/3", ["0", ".61"], "3.32")
    k, t, u, v, a = map(Q, (".959", ".15", ".69", ".31", ".21"))
    require(projection(e, t, 0) > k and e / k < Q(".312"), "endpoint ratio")
    require(Q(".312") / k < Q(".326") and e * Q(".326") < Q(".098"), "mixed norm")
    require(a / k < Q(".22") and e * Q(".22") < Q(".066"), "smaller case")
    require(
        (u - v * Q(".312")) * (u - v * a) * (v - u * Q(".066")) > Q(".22") * e, "small ratio"
    )
    require((4 - 2 * Q(".098") - t) * a * a > t, "positive real part")
    require((u - v * Q(".312")) * u * (v - u * Q(".098")) > Q(".326") * e, "large ratio")


def main():
    roots()
    eight()
    six()
    print("Both sets of exact inequalities passed.")


if __name__ == "__main__":
    main()
