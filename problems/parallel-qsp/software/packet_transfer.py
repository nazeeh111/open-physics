"""Certify the effect of moving one root in the two purity window examples."""

from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from math import ceil
from pathlib import Path

from countcuts_check import Reader
from packet_prices import convert, decimal
from packet_reference import side
from packet_window import H, M, N, certificate
from profiles_check import parse
from verify import require


def signed(value, upper=False):
    if value < 0:
        return "-" + decimal(-value, not upper)
    return decimal(value, upper)


def build(folder, write=False):
    checked = certificate(folder)
    output = StringIO()
    writer = None
    for i, case in enumerate(checked["cases"]):
        types = parse(case["sites"])
        h = types[0][0]
        p = 256
        old = Reader(types, p)

        def peaks(counts, h=h, p=p):
            z, m, l = counts
            a, b = side(1 + h, m, l, z, p)
            c, d = side(1 - h, l, m, z, p)
            contrast = [a - d, b - c]
            require(contrast[0] > 0 or contrast[1] < 0, "uncertain end")
            return max(a, c), max(b, d), contrast

        # The full polynomial may have a very small but nonzero imbalance.
        a, b, _ = peaks([H, M, 1])
        u, v = old.enclose((H, M, 1))
        trials = []
        for j in range(508, 517):
            first = (N // 2 - j, j, 0)
            second = (N // 2 - 1 - (M - j), M - j, 1)
            x, y, g = peaks(first)
            w, z, k = peaks(second)
            low = 2 * (x + w - b)
            high = 2 * (y + z - a)
            t, s = old.objective(first)
            require(max(low, t - v) <= min(high, s - u), "critical comparison")
            lo, hi = convert(low, high, p)
            l = ceil(73780 * lo**4)
            r = ceil(73780 * hi**4)
            row = {
                "center": ("original", "shifted")[i],
                "first": j,
                "second": M - j,
                "first_side": "left" if g[0] > 0 else "right",
                "second_side": "left" if k[0] > 0 else "right",
                "K_lo": decimal(lo),
                "K_hi": decimal(hi, True),
                "trials_lo": l,
                "trials_hi": r,
            }
            for prefix, contrast in (("first", g), ("second", k)):
                row[prefix + "_log2_ratio_lo"] = signed(Q(contrast[0], 1 << p))
                row[prefix + "_log2_ratio_hi"] = signed(Q(contrast[1], 1 << p), True)
                require(
                    Q(row[prefix + "_log2_ratio_lo"])
                    <= Q(contrast[0], 1 << p)
                    <= Q(contrast[1], 1 << p)
                    <= Q(row[prefix + "_log2_ratio_hi"]),
                    "signed bounds",
                )
            trials.append((lo, hi, j))
            if j == 511:
                require(
                    l == r == checked[("fixed_trials", "shifted_trials")[i]], "budget"
                )
            if not writer:
                writer = DictWriter(output, list(row), lineterminator="\n")
                writer.writeheader()
            writer.writerow(row)
        require(
            trials[3][2] == 511
            and trials[3][1] < min(a for a, b, j in trials if j != 511),
            "winner",
        )
    table = folder / "transfer.csv"
    if write and not table.exists():
        table.write_bytes(output.getvalue().encode())
    require(table.read_bytes() == output.getvalue().encode(), "transfer table changed")
    print("Verified two constant-degree windows and 18 continuous price brackets.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    build(args.folder, args.build)
