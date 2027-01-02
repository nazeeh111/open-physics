"""Check exact achieved costs against both continuous sorting certificates."""
from fractions import Fraction as Q
from math import ceil
from csv import DictWriter
from io import StringIO
from compare import (BITS, HERE, REFERENCE, TAGS, allocate, checked, exp_bound, probe_check,
                     read, reassign, require, sqrt_interval)


def exact_price(table, row, packets):
    a, b = Q(-3, 4), Q(3, 4)
    for low, anchor, high in [(-1, a, 0), (0, b, 1)]:
        probe_check.envelope(table, row, packets, low, anchor, high)
    return max(probe_check.price(table, row, a), probe_check.price(table, row, b))


def run(tag):
    doc = probe_check.read(REFERENCE / (tag + ".json"))
    data = {"k": doc["k"], "quadratics": doc["types"]}
    base, _ = allocate(data)
    other = reassign(data, base)
    ref = probe_check.read(REFERENCE / (tag + ".proof.json"))
    best2 = probe_check.verify(doc, ref)["squared"]
    table = probe_check.inventory(doc)
    n = sum(m for _, _, m in table)
    m = n // 10
    require(n == 10*m and ref["points"] == ["-3/4", "3/4"], "unexpected shape")
    full = exact_price(table, [c for _, _, c in table], 2*m)
    values = dict(tag=tag, optimal_trials=ceil(73780*best2**2))
    for name, rows, folder in (("sorted", base, "receipts"), ("paired", other, "paired")):
        result, _ = checked(data, rows, tag, folder, False)
        current = exact_price(table, rows[0], m) * exact_price(table, rows[1], m) / full
        l, h = result["log_cost"]
        # For the default, use 8 pieces so the exponent is below one.
        pieces = 8 if name == "sorted" else 1
        den = (1 << (BITS+6))*pieces
        lo = exp_bound(Q(2*l,den),False)**pieces
        hi = exp_bound(Q(2*h,den),True)**pieces
        require(best2 < current and lo <= current <= hi, "continuous price mismatch")
        values[name+"_score"] = abs(sum(c*u for c,u in zip(rows[0],ref["scores"],strict=True)))
        left, right = sqrt_interval(current/best2, 12)
        values[name+"_ratio_lo"],values[name+"_ratio_hi"] = left,right
        values[name+"_trials"] = ceil(73780*current**2)
    return values


def main():
    text = StringIO(newline="")
    writer = None
    for tag in TAGS:
        row = run(tag)
        if writer is None:
            writer = DictWriter(text, fieldnames=list(row),lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        print("verified both achieved prices and brackets on", tag, flush=True)
    destination = HERE / "exact.csv"
    if destination.exists():
        require(destination.read_text(encoding="ascii")==text.getvalue(),"table changed")
    else:
        with destination.open("x", encoding="ascii", newline="") as f:
            f.write(text.getvalue())


if __name__ == "__main__":
    main()
