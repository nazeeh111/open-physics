"""Check both figure data sets and the printed example table.

Uses exact fractions and integer root signs. Logarithms are bounded with
a rational series. Locating a cell by a floating-point cosine is harmless
because the integer sign and degree tests must then pass independently.
"""

from fractions import Fraction as F
from math import ceil, cos, pi, prod
from pathlib import Path

import study
import verify

BASE = Path(__file__).resolve().parents[1]
TEX = BASE.parent if BASE.name == "anc" else BASE


def require(value, message):
    if not value:
        raise ArithmeticError(message)


def cheb(k, x):
    a, b = F(1), x
    for _ in range(1, k):
        a, b = b, 2 * x * b - a
    return b


def direct(k):
    """Each zero gives an independent linear slot."""
    cells = []
    d = 10**12
    for j in range(k // 2):
        a = int(d * cos((2 * j + 1) * pi / (2 * k)))
        for left in (a, a - 1, a + 1):
            lo, hi = F(left, d), F(left + 1, d)
            if cheb(k, lo) * cheb(k, hi) < 0:
                cells.append((lo, hi))
                break
        else:
            raise ArithmeticError("cosine cell")
    require(
        2 * len(cells) + k % 2 == k and (not k % 2 or cheb(k, F(0)) == 0), "root count"
    )
    for j, (a, b) in enumerate(cells):
        require(0 < a < b < 1 and (not j or b < cells[j - 1][0]), "overlap")
    return [4 ** (k - 1) * prod(1 + row[t] for row in cells) ** 4 for t in (0, 1)]


def small_log(x):
    """Natural log of a rational in [1,2] via arctanh."""
    require(1 <= x <= 2, "series range")
    t = F(x - 1, x + 1)
    lo = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(15))
    return lo, lo + 2 * t**31 / (31 * (1 - t * t))


def natural(x):
    x = F(x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**e:
        e -= 1
    require(e >= 0, "negative exponent")
    u = x / (1 << e)
    d = 1 << 50
    j = u.numerator * d // u.denominator
    a, b = small_log(F(2))
    return e * a + small_log(F(j, d))[0], e * b + small_log(min(F(j + 1, d), 2))[1]


def rounded(x, digits):
    d = 10**digits
    m = int(d * x + F(1, 2))
    return f"{m // d}.{m % d:0{digits}d}"


def log10_label(low, high):
    l, u = natural(10)
    a = rounded(natural(low)[0] / u, 5)
    b = rounded(natural(high)[1] / l, 5)
    require(a == b, "log rounding is not determined")
    return a


def plot():
    single = []
    signed = []
    a, b = 1, 1
    for k in range(2, 17):
        a, b = b, a + 2 * b
        single.append(f"({k},{log10_label(*direct(k))})")
        signed.append(f"({k},{log10_label(b * b, b * b)})")
    return [
        r"\def\oneProduct{" + " ".join(single) + "}",
        r"\def\signedProducts{" + " ".join(signed) + "}",
    ]


def flow():
    # The diagram shows k=3, z=0, where the lifting factor s(z) is one.
    h = [36, 192, 192, 0]
    capacity = [F(h[j] + h[j + 1], 6) for j in range(3)]
    amount = [F(h[j], 2 * j + 1) for j in range(3)]
    amount[0] = amount[0] / 3 + amount[1] / 8
    used = [amount[0] + 16, amount[1], amount[2] - 16]
    require(amount == [20, 64, F(192, 5)], "adjusted loads")
    require(capacity == [38, 64, 32] and used == [36, 64, F(112, 5)], "assigned loads")
    require(capacity[-1] - used[-1] >= 9, "reserve")


def table():
    lines = []
    for label in ("cheb", "power", "window", "tilt", "shift"):
        path = BASE / "cases" / f"{label}-08.json"
        request = study.request(8, label, "0")
        data = verify.check(verify.read(path), request)
        nums = [rounded(study.polarization(request), 3), rounded(data["upper"], 3)]
        require(rounded(data["lower"], 3) == nums[-1], "restricted rounding")
        # Show a lower bound rounded down, including the last digit.
        x = int(data["exact_full"] * 1000)
        nums.append(f"{x // 1000}.{x % 1000:03d}")
        lines.append(f"{label.capitalize()} & " + " & ".join(nums) + r" \\")
    return lines


def budgets():
    source = (TEX / "results.tex").read_text(encoding="utf-8")
    for multiplier in (4, 16):
        weight = multiplier / (F(3, 4) ** 6 * F(1, 4) ** 2)
        counts = [ceil(2 * 10**4 * weight * weight * t) for t in natural(40)]
        require(counts[0] == counts[1], "trial rounding")
        tex = format(counts[0], ",").replace(",", r"\,")
        require(tex in source and str(weight) in source, "trial estimate")


def main():
    flow()
    budgets()
    for file, lines in (("comparison.tex", plot()), ("results.tex", table())):
        source = (TEX / file).read_text(encoding="utf-8")
        for row in lines:
            require(source.splitlines().count(row) == 1, f"missing item {row}")
    print(
        "Verified 30 plotted values, the width-three assignment, 15 table entries and two trial estimates."
    )


if __name__ == "__main__":
    main()
