"""Rational checks of the constants and count formulas in the family argument."""
from fractions import Fraction as Q

from compare import (HERE, REFERENCE, TAGS, allocate, probe_check, read,
                     reassign, require)


def constants():
    # Narrow intervals after the perturbations of either public construction.
    err = Q(1, 10**6)
    lo, hi, a, b = map(Q, ("1.3194", "1.32", "2.29", "2.298"))
    require((lo+err)**5 < 4 < (hi-err)**5, "unit interval")
    require((a+err)**5 < 64 < (b-err)**5, "triple interval")

    def odds(x):
        return (49*x+1)/(x+49)

    z = odds(lo)
    require(odds(hi)**10 < z**11 and odds(a)**5 > z**14 and odds(b) < z**3,
            "vote intervals")
    require((b-1)/(b+1) < Q(2,5), "regularity")
    require(4*(1+Q(3,10))/(Q(25,16)+Q(3,5)) > Q(12,5), "decay floor")
    require(2*(Q(64,25)-Q(12,5)) < Q(12,5), "heap chooses other label")
    require(Q(6,7)*err/(1-Q(6,7)*err) < err, "exponential excess")


def score(row, weights):
    return abs(sum(n*b for n,b in zip(row,weights,strict=True)))


def run(tag):
    m = int(tag.split("-")[1])
    doc = probe_check.read(REFERENCE/(tag+".json"))
    data = {"k":2, "quadratics":doc["types"]}
    rows, stats = allocate(data)
    alt = reassign(data, rows)
    h = m//6
    weights = [5,-5]+[3,-3]*h+[1,-1]*(m-h)
    r = min(m,9)
    require(stats["tail"] == 2*r, "regular reserve length")
    for row in rows:
        require(row[:2] == [2*m,2*m] and score(row,weights) == r+2*min(r,h),
                "default score")
    for row in alt:
        require(row[:2] == [2*m,2*m] and score(row,weights) == 1, "paired score")
    require(rows==read(HERE/"receipts"/(tag+".json"))["rows"] and
            alt==read(HERE/"paired"/(tag+".json"))["rows"], "stored row")


if __name__ == "__main__":
    constants()
    for tag in TAGS:
        run(tag)
    print("Verified the rational inequalities and both score formulas on all 14 inputs.")
