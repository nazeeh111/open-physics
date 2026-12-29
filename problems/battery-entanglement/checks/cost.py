"""Classical optimization of the ground-start cost. Python 3.11+, no packages.

Costs are in bits. Use --m 64 --fraction 0.5, --m 32 --bits 4, or --weights 4,3,2,1.
The interval describes proved analytical bounds, evaluated with floating point.
All sign multiplicities are counted with integers.
"""

import csv
import sys
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import comb, exp, fsum, isfinite, isqrt, log, log1p, sqrt

LN2 = log(2)


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


@dataclass(frozen=True)
class Cost:
    lower: float
    upper: float
    exact_formula: bool
    tilt: float
    achieved: float


def distribution(weights):
    """Return integer counts indexed by the squared, unnormalized walk."""
    a = sorted(weights, reverse=True)
    if not a or any(type(x) is not int or x <= 0 for x in a):
        raise ValueError("Use positive integer weights.")
    pairs = [sum(a[i : i + 2]) for i in range(0, len(a), 2)]
    counts = Counter()
    if a[0] == a[-1]:
        # Orientation of the single leftover sign can be fixed by global reversal.
        m, n = len(a), len(a) // 2
        for j in range(n + 1):
            counts[(a[0] * (m - 4 * j)) ** 2] += comb(n, j) * (1 + m % 2)
    else:
        walk = {0: 1}
        for b in pairs:
            updated = Counter()
            for total, multiplicity in walk.items():
                for choice in (total - b, total + b):
                    updated[choice] += multiplicity
            walk = updated
        for value, multiplicity in walk.items():
            counts[value * value] += multiplicity
    require(sum(counts.values()) == 2 ** len(pairs), "lost sign configurations")
    require(counts[sum(a) ** 2] == 2, "wrong mass at full alignment")
    require(
        sum(s * n for s, n in counts.items())
        == (2 ** len(pairs)) * sum(b * b for b in pairs),
        "wrong product threshold",
    )
    return pairs, dict(sorted(counts.items()))


def benchmark(m):
    """sqrt(2/m), rounded down at 30 decimal places so the theorem applies."""
    return Fraction(isqrt((2 * 10**60) // m), 10**30)


def gaussian_lower(x):
    return max(0.0, (x - 2) / 4 - log(x / 2) / 2) / LN2 if x > 2 else 0.0


class Model:
    def __init__(self, weights):
        weights = sorted(weights, reverse=True)
        pairs, counts = distribution(weights)
        self.m = len(weights)
        self.weights = weights
        self.total = sum(weights) ** 2
        self.floor = Fraction(sum(b * b for b in pairs), self.total)
        self.full_bits = len(pairs) - 1
        self.equal = weights[0] == weights[-1]
        # Pairing is proved exact through 14 generators, and in any size if
        # mismatches are confined to the strongest pair or to the weakest pair.
        paired = weights + [0] * (self.m % 2)
        mismatch = [x != y for x, y in zip(paired[::2], paired[1::2], strict=True)]
        self.closed = self.m <= 14 or not any(mismatch[1:]) or not any(mismatch[:-1])
        # Keep the gap from full power. Form the integer difference before
        # division. A positive gap can disappear if we round the square first.
        self.law = [
            ((self.total - s) / self.total, log(n) - len(pairs) * LN2)
            for s, n in counts.items()
        ]

    def deficit(self, t):
        """Mean deficit and KL cost. Center at the largest possible square."""
        if t == 0:
            return float(1 - self.floor), 0.0
        logp = [q - t * d for d, q in self.law]
        pivot = max(logp)
        v = [exp(x - pivot) for x in logp]
        total = fsum(v)
        prob = [x / total for x in v]
        gap = fsum(p * d for p, (d, _) in zip(prob, self.law))
        logz = pivot + log(total)
        cost = fsum(p * (-t * d - logz) for p, (d, _) in zip(prob, self.law)) / LN2
        return gap, max(cost, 0.0)

    def at(self, w):
        if not isfinite(w) or w < 0 or w > 1:
            raise ValueError("Choose a fraction in [0,1].")
        # A float designates the actual binary64 value. The CLI accepts exact
        # decimal and rational inputs, even when an endpoint is very close.
        w = Fraction(w)
        if w == 1 and self.full_bits:
            return Cost(self.full_bits, self.full_bits, True, float("inf"), 1.0)
        if w <= self.floor:
            return Cost(0.0, 0.0, True, 0.0, float(self.floor))
        target = float(1 - w)
        if target == 0 or self.law[-2][0] == 0:
            raise ArithmeticError("Power gap too small to represent as binary64.")
        lo, hi = 0.0, 1.0
        while self.deficit(hi)[0] > target:
            lo, hi = hi, hi * 2
            if not isfinite(hi):
                raise ArithmeticError("Required tilt exceeds binary64 range.")
        for _ in range(75):
            middle = lo + (hi - lo) / 2
            if middle == lo or middle == hi:
                break
            if self.deficit(middle)[0] > target:
                lo = middle
            else:
                hi = middle
        gap, bits = self.deficit(hi)
        require(
            abs(gap / target - 1.0) < 1e-9, ("relative deficit residual", gap, target)
        )
        mean = 1 - gap
        if self.closed:
            return Cost(bits, bits, True, hi, mean)
        return Cost(max(0.0, bits - 1 / 8), bits, False, hi, mean)

    def fraction_for_bits(self, bits):
        """Invert the paired curve in the tilt parameter, avoiding nested solves."""
        if not isfinite(bits) or bits < 0:
            raise ValueError("Use a finite nonnegative budget.")
        if bits == 0:
            return float(self.floor)
        if bits >= self.full_bits:
            return 1.0
        lo, hi = 0.0, 1.0
        while self.deficit(hi)[1] < bits:
            lo, hi = hi, hi * 2.0
            if not isfinite(hi):
                raise ArithmeticError("Required tilt exceeds binary64 range.")
        for _ in range(75):
            mid = lo + (hi - lo) / 2
            if mid in (lo, hi):
                break
            if self.deficit(mid)[1] < bits:
                lo = mid
            else:
                hi = mid
        gap, cost = self.deficit(lo)
        require(abs(cost - bits) <= 2e-9 * (1 + bits), ("budget residual", cost, bits))
        return max(float(self.floor), 1 - gap)

    def fractions(self, bits):
        """Best ER interval and attainable fraction from the explicit pure state."""
        lo = self.fraction_for_bits(bits)
        if bits == 0 or bits >= self.full_bits:
            return lo, lo, lo
        hi = lo if self.closed else self.fraction_for_bits(bits + 1 / 8)
        left, right = float(self.floor), 1.0
        for _ in range(75):
            mid = (left + right) / 2
            if mid in (left, right):
                break
            if self.pure_bits(mid) <= bits:
                left = mid
            else:
                right = mid
        return lo, hi, left

    def exact_two_groups(self, w):
        """Least pure entropy and formation cost in bits, m=2,3,4."""
        if self.m > 4 or not 0 <= w <= 1:
            raise ValueError("Expected a target in [0,1] and at most two groups.")
        if w <= self.floor:
            return 0.0
        v = float((Fraction(w) - self.floor) / (1 - self.floor))
        p = v * v / (2 * (1 + sqrt(max(0.0, 1 - v * v))))
        return -(p * log(p) + (1 - p) * log1p(-p)) / LN2 if p > 0 else 0.0

    def exact_six(self, w):
        """Return minimum pure entropy and minimum formation in bits at six equal weights."""
        if self.m != 6 or not self.equal or not 0 <= w <= 1:
            raise ValueError("Expected six equal weights and a fraction in [0,1].")
        if w <= self.floor:
            return 0.0, 0.0
        f = (9 * Fraction(w) - 1) / 8
        # Rationalize the smaller mass to avoid cancellation near the threshold.
        p = (float(4 * f - 1) / (2 * (sqrt(3 * f) + sqrt(1 - f)))) ** 2
        pure = (-(1 - p) * log1p(-p) - p * log(p / 3)) / LN2 if p else 0.0
        ef = pure if f <= Fraction(3, 4) else 2 - 2 * float(1 - f) * log(3) / LN2
        return pure, ef

    def pure_bits(self, w):
        """Entropy of the explicit coherent superposition, an upper bound."""
        if not 0 <= w <= 1:
            raise ValueError("Choose a fraction in [0,1].")
        w = Fraction(w)
        if w <= self.floor:
            return 0.0
        if w == 1:
            return float(self.full_bits)
        eta = float((w - self.floor) / (1 - self.floor))
        p = eta * (1 - 2.0 ** (-self.full_bits))
        if p <= 0:
            return 0.0
        if p >= 1:
            return float(self.full_bits)
        # Probability 1-p on the paired product and eta/D on each other label.
        return p * self.full_bits - (p * log(eta) + (1 - p) * log1p(-p)) / LN2


def rate(x):
    return 1.0 if x == 1 else ((1 + x) * log1p(x) + (1 - x) * log1p(-x)) / (2 * LN2)


def examples(out):
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(
        [
            "m",
            "target",
            "peak_fraction",
            "ratio_to_commuting",
            "lower_bits",
            "upper_bits",
            "pure_construction_bits",
            "exact_formula",
        ]
    )
    for m in (
        2,
        3,
        4,
        5,
        6,
        12,
        13,
        15,
        16,
        31,
        32,
        64,
        93,
        95,
        127,
        128,
        256,
        512,
        1024,
    ):
        model = Model([1] * m)
        for name, w in (
            ("product", model.floor),
            ("benchmark", benchmark(m)),
            ("quarter", 0.25),
            ("half", 0.5),
            ("full", 1.0),
        ):
            result = model.at(w)
            writer.writerow(
                [
                    m,
                    name,
                    f"{float(w):.10f}",
                    f"{w * sqrt(m / 2):.10f}",
                    f"{result.lower:.8f}",
                    f"{result.upper:.8f}",
                    f"{model.pure_bits(w):.8f}",
                    "yes" if result.exact_formula else "bounds",
                ]
            )


def check():
    for m, target in zip(
        range(2, 6), (1, Fraction(5, 9), Fraction(1, 2), Fraction(9, 25))
    ):
        require(Model([1] * m).floor == target, ("draft weight", m))
    for weights in [[1] * m for m in range(2, 18)] + [
        [7, 3, 1],
        [5, 5, 3, 3],
        [9, 6, 4, 4, 2, 1],
    ]:
        model = Model(weights)
        pairs, counts = distribution(weights)
        brute = Counter(
            sum(e * b for e, b in zip(eps, pairs)) ** 2
            for eps in product((-1, 1), repeat=len(pairs))
        )
        require(counts == brute, "integer multiplicities vs all sign patterns")
        last = -1.0
        for i in range(31):
            w = i / 30
            c = model.at(w)
            require(
                c.lower >= -1e-12
                and c.upper >= last - 2e-10
                and c.upper <= model.full_bits + 1e-9,
                ("monotonicity", weights, w),
            )
            require(c.exact_formula or c.upper - c.lower <= 0.125000001, "eighth bit")
            require(
                c.lower <= model.pure_bits(w) + 1e-9, "pure construction comparison"
            )
            if model.m <= 4:
                least = model.exact_two_groups(w)
                require(
                    c.upper - 1e-9 <= least <= model.pure_bits(w) + 1e-9,
                    "two-group entropy bounds",
                )
            last = c.upper
            if model.m == 4 and model.equal and 0.5 < w < 1:
                expected = 1 + (w * log(w) + (1 - w) * log1p(-w)) / LN2
                require(abs(expected - c.upper) < 1e-11, "four-edge closed form")
    six = Model([1] * 6)
    last_slope = 0.0
    prev = 0.0
    for j in range(1801):
        w = Fraction(j, 1800)
        pure, ef = six.exact_six(w)
        require(
            six.at(w).upper - 2e-12 <= ef <= pure + 2e-12
            and pure <= six.pure_bits(w) + 2e-12,
            ("six bounds", w),
        )
        if w > Fraction(1, 3):
            f = float((9 * w - 1) / 8)
            z = ((sqrt(f) + sqrt(3 * (1 - f))) / 2) ** 2
            require(
                abs((1 + 2 * (sqrt(z) + sqrt(3 * (1 - z))) ** 2) / 9 - float(w))
                < 1e-11,
                "six amplitudes",
            )
        require(ef - prev + 2e-12 >= last_slope, ("convexified slope", w))
        last_slope, prev = ef - prev, ef
    require(
        six.exact_six(Fraction(8, 9))[0] > six.exact_six(Fraction(8, 9))[1] + 1e-4,
        "strict chord",
    )
    # Deliberately separate the last binary64 before 1 from the nearest
    # 16-digit decimal. The two commands specify different physical targets.
    for a, target in [
        (3, Fraction(3, 4)),
        (10**16, 0.9999999999999999),
        (10**16, Fraction("0.9999999999999999")),
        (10**18, Fraction(10**18 - 1, 10**18)),
        (10**90, Fraction(10**90 - 1, 10**90)),
    ]:
        model = Model([a, a, 1, 1])
        require(model.at(1).lower == 1, "full alignment costs one bit")
        require(model.at(model.floor).upper == 0, "exact product threshold")
        p = float(1 - (1 - Fraction(target)) * Fraction((a + 1) ** 2, 4 * a))
        predicted = 1 + (p * log(p) + (1 - p) * log1p(-p)) / LN2
        require(
            abs(model.at(target).upper - predicted) < 2e-12,
            ("unequal pairs", a, target),
        )
    for weights, exact in [
        (list(range(14, 0, -1)), True),
        (list(range(15, 0, -1)), False),
        ([9, 8] + [2] * 14, True),
        ([8] * 14 + [3], True),
        ([9, 8] + [2] * 13, False),
        ([8] * 6 + [5, 4] + [2] * 8, False),
    ]:
        model = Model(weights)
        require(model.closed == exact, ("pattern", weights))
        for budget in (
            0,
            0.01,
            0.5,
            1.5,
            model.full_bits - 0.05,
            model.full_bits,
            model.full_bits + 1,
        ):
            low, high, trial = model.fractions(budget)
            require(
                float(model.floor) <= trial <= low + 1e-10 and low <= high <= 1.0,
                "inverse order",
            )
            if budget == 0 or budget >= model.full_bits or exact:
                require(low == high, "inverse exact regime")
            target = min(model.full_bits, budget)
            require(abs(model.pure_bits(trial) - target) < 1e-9, "pure inverse")
            require(abs(model.at(low).upper - target) < 1e-9, "paired inverse")
            if not exact and 0 < budget < model.full_bits - 1 / 8:
                require(abs(model.at(high).lower - target) < 1e-9, "inverse bound")
    # Weighted transform estimate with discontinuous weights and uneven pairs.
    for weights in (
        [19, 9, 7, 5, 3, 2, 1],
        [11, 11, 8, 8, 1, 1],
        [200, 1, 1],
        [1] * 23,
    ):
        pairs, _ = distribution(weights)
        for t in (0.0, 0.001, 0.17, 2.0, 100.0):

            def correction(x):
                return log1p(exp(-2 * x)) - LN2

            gap = fsum(correction(2 * t * a) for a in weights) / 2
            gap -= fsum(correction(t * b) for b in pairs)
            require(-1e-12 <= gap <= LN2 / 2 + 1e-12, "telescoping gap")
    for m in (95, 127, 337, 1025):
        model = Model([1] * m)
        wb = benchmark(m)
        result = model.at(wb)
        require(result.exact_formula, "benchmark proof at every odd size")
        near = model.at(wb + Fraction(1, 10**6))
        require(result.upper <= near.lower <= near.upper, "continuity at the benchmark")
        require(
            near.exact_formula and model.at(0.5).exact_formula,
            "odd walk exact above benchmark",
        )
    for m in (16, 64, 256, 1024):
        model = Model([1] * m)
        for w in (2 / m, 4 / m, sqrt(2 / m), 0.5, 0.9, 1 - 1e-8):
            c = model.at(w)
            lead = m / 2 * rate(sqrt(w))
            require(
                lead - log1p(m * LN2) / LN2 - 1e-7 <= c.lower <= c.upper <= lead + 1e-7,
                ("rate bound", m, w),
            )
            require(gaussian_lower(m * w) <= c.lower + 1e-9, "small signal")
    print(
        "OK. Integer sign counts, odd correction, tilts, weighted gaps, rates and endpoints."
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--m", type=int, default=64)
    parser.add_argument("--weights", help="Comma-separated positive integers")
    command = parser.add_mutually_exclusive_group()
    command.add_argument(
        "--bits",
        type=float,
        help="Invert the relative entropy curve at this budget in bits",
    )
    command.add_argument(
        "--fraction",
        type=Fraction,
        default=Fraction(1, 2),
        help="Exact decimal or rational target in [0,1]",
    )
    command.add_argument(
        "--benchmark",
        action="store_true",
        help="Use the equal-load commuting peak as target for a uniform matching",
    )
    parser.add_argument("--examples", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    elif args.examples:
        examples(sys.stdout)
    else:
        if args.weights is not None:
            try:
                weights = [int(x) for x in args.weights.split(",")]
            except ValueError:
                parser.error("Use a comma-separated list of positive integers.")
            if len(weights) < 2 or min(weights) < 1:
                parser.error("Use at least two strictly positive weights.")
            if len(weights) > 36:
                parser.error(
                    "The unequally weighted enumerator is intended for up to 36 entries."
                )
        else:
            if not 2 <= args.m <= 10000:
                parser.error(
                    "Use 2 to 10000 matching edges for this finite calculation."
                )
            weights = [1] * args.m
        model = Model(weights)
        if args.bits is not None:
            if not isfinite(args.bits) or args.bits < 0:
                parser.error("Use a finite nonnegative budget.")
            low, high, trial = model.fractions(args.bits)
            print(
                f"m={model.m}, product threshold {model.floor}, budget {args.bits:.10g} bits"
            )

            def interval(x, y):
                return (
                    f"≈ {x:.10g}"
                    if x == y
                    else f"approximately in [{x:.10g}, {y:.10g}]"
                )

            print("Best fraction with a relative entropy budget", interval(low, high))
            if model.equal:
                scale = sqrt(model.m / 2)
                print(
                    "Ratio to the equal-load commuting peak",
                    interval(low * scale, high * scale),
                )
            print(f"Explicit pure state at this budget reaches fraction ≈ {trial:.10g}")
            return
        if not 0 <= args.fraction <= 1:
            parser.error("Choose a fraction in [0,1].")
        if args.benchmark and (not model.equal or model.m < 2):
            parser.error("The commuting benchmark is defined for uniform m >= 2.")
        target = benchmark(model.m) if args.benchmark else args.fraction
        result = model.at(target)
        name = (
            f"commuting peak (≈ {float(target):.10g})"
            if args.benchmark
            else str(target)
        )
        print(f"m={model.m}, product threshold {model.floor}, target {name}")
        if result.exact_formula:
            unit = "bit" if result.upper == 1 else "bits"
            print(f"Minimum relative entropy ≈ {result.upper:.10g} {unit}")
        else:
            print(
                f"Minimum relative entropy approximately in [{result.lower:.10g}, {result.upper:.10g}] bits"
            )
        print(f"Paired mean square ≈ {result.achieved:.17g}, tilt ≈ {result.tilt:.12g}")
        print(f"Explicit pure state uses ≈ {model.pure_bits(target):.10g} bits")
        if model.m <= 4:
            print(
                f"Least pure entropy and formation cost ≈ {model.exact_two_groups(target):.10g} bits"
            )
        elif model.m == 6 and model.equal:
            pure, ef = model.exact_six(target)
            print(f"Least pure entropy ≈ {pure:.10g} bits")
            print(f"Least entanglement of formation ≈ {ef:.10g} bits")


if __name__ == "__main__":
    main()
