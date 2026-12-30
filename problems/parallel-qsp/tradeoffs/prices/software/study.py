"""Verify the numerical comparisons and plotted values in the paper.

Use the canonical cases after running large.py and compare.py.
All acceptance checks use integer or rational bounds, even for log axes.
"""

from csv import DictReader
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

from large import instances
from price_check import need, read, verify
from resources import resources

CASES = Path(__file__).resolve().parent.parent / "cases"


def log_bound(x):
    """Enclose ln(x), x>=1, by powers of two and the atanh series."""
    x = Q(x)
    need(x >= 1, "positive log expected")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < (1 << e):
        e -= 1

    def series(t):
        z = (t - 1) / (t + 1)
        power = z
        lo = 0
        for i in range(1, 141, 2):
            lo += 2 * power / i
            power *= z * z
        return lo, lo + 2 * power / (141 * (1 - z * z))

    a, b = series(Q(2))
    c, d = series(x / (1 << e))
    return e * a + c, e * b + d


def log_axis(n, label):
    a, b = log_bound(n)
    c, d = log_bound(10)
    y, delta = Q(label), Q("0.00005")
    need(y - delta < a / d <= b / c < y + delta, "trial tick")


def checked(name):
    p = dict(instances())[name]
    return verify(p, read(CASES / (name + ".json")), bits=48, exact=True)


def window():
    p = Q(15, 16) ** 15 / 16
    a = Q(7, 8) ** 14 / 64
    apart, paired = (4 / p) ** 2, a / p**2
    result = checked("window")
    expected = [[14, 1, 1]] * 2 + [[16, 0, 0]] * 2
    need(sorted(result["rows"]) == expected, "paired rows")
    lo, hi = map(Q, resources(result, digits=42)["minimum"]["K"])
    need(lo <= paired <= hi, "paired amplitude")
    need(Q("4.27596") < paired < Q("4.27597"), "rounded paired cost")
    need(Q("28393.678") < apart < Q("28393.679"), "rounded separate cost")
    for val, count in ((apart, 7672396980117981507093), (paired, 3946229)):
        need(
            all(ceil(2 * val**4 * 1600 * t) == count for t in log_bound(40)),
            "range-only count",
        )
    need(Q("1.944e15") < (apart / paired) ** 4 < Q("1.945e15"), "relative budget")
    need(Q(1, 8) * (Q(3, 4 * 2**30) / p) ** 4 < Q(1, 10**31), "maximally mixed")
    print("Paired and separated window costs, range ceilings and mixed-state bound verified.")


def stress():
    for name, degrees, rounded, ticks, runs in (
        ("real-12-half", 500000000000, "373.13", "14.3595", 228815743100298),
        ("real-12-fill", 933333333334, "18.08", "9.1004", 1259964907),
        ("real-12-free", 604252542397, "4.04", "6.4963", 3135295),
    ):
        r = checked(name)
        need(max(r["degrees"]) == degrees, name)
        b = resources(r)
        lo, hi = map(Q, b["chosen"]["K"])
        need(Q(rounded) - Q(1, 200) < lo <= hi < Q(rounded) + Q(1, 200), "label")
        need(int(b["compiled"]["runs"]) == runs == int(b["exact_norm_runs"]), "trials")
        log_axis(runs, ticks)
    r = checked("mixed-12-free")
    lo, hi = map(Q, resources(r, digits=39)["minimum"]["K"])
    need(Q("4.14252e-21") < lo - 1 <= hi - 1 < Q("4.14253e-21"), "small positive")
    need(72980610 < Q(228815743100298, 3135295) < 72980611, "budget comparison")
    print("Degree shares, logarithmic labels, rounded costs and positive excess verified.")


def matched():
    with (CASES / "matched.csv").open(encoding="utf-8") as f:
        rows = list(DictReader(f))
    need(len(rows) == 17 and all(t["same_up_to_order"] == "True" for t in rows), "allocations")
    for field, count in (("records", 12), ("bytes", 9), ("norm_rows", 0)):
        wins = [int(t["price_" + field]) - int(t["box_" + field]) for t in rows]
        need(all(x != 0 for x in wins) and sum(x < 0 for x in wins) == count, field)
    print("Matched comparison counts verified against the replay summary.")


if __name__ == "__main__":
    window()
    stress()
    matched()
