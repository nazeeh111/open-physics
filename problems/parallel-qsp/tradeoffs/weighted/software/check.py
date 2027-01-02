"""Independently certify a weighted search, using integers and exact fractions."""
import argparse
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json


GRID = 1 << 128         # positions in the scaled coordinate t = (n-r) x / b
RADIUS = 1 << 48        # +/- 2^-80 in t for each unknown optimal root
BASE = 1 << 112         # B and the inverse two-site parameter Z
UNIT = 1 << 384         # common denominator of nonnegative power bounds


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read(path):
    def unique(fields):
        row = dict(fields)
        require(len(row) == len(fields), "duplicate JSON field")
        return row
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def power(a, b, exponent, up):
    """Directed bound for UNIT * (a/b)^exponent by nonnegative squaring."""
    require(a >= 0 and b > 0 and exponent >= 0, "invalid power")
    x = (a*UNIT+(b-1 if up else 0))//b
    rounding = UNIT-1 if up else 0
    y = UNIT
    while exponent:
        if exponent & 1:
            y = (y*x+rounding)//UNIT
        exponent >>= 1
        if exponent:
            x = (x*x+rounding)//UNIT
        require(max(x, y).bit_length() <= 8192, "power budget")
    return y


def stationary(v, roots, end, N):
    """Numerator of (log weighted modulus)' with positive denominator."""
    val, slope = 1, 0
    for root in roots:
        val, slope = val*(v-root), slope*(v-root)+val
    return ((end-v)*slope-N*val)*(1 if val > 0 else -1)


def enclose(N, roots, peaks):
    """Return scaled alternating floor, ceiling and their test nodes."""
    end = N*GRID
    require(all(type(z) is int and 0 < z < end for z in roots+peaks),
            "invalid scaled position")
    tests = [0]
    low = high = UNIT*prod(roots)
    for i, center in enumerate(peaks):
        a, b = center-3, center+3
        right = roots[i+1] if i+1 < len(roots) else end
        require(roots[i]+RADIUS < a-RADIUS and b+RADIUS < right-RADIUS,
                "roots and contacts do not strictly interlace")
        require(stationary(a, roots, end, N) > 0 > stationary(b, roots, end, N),
                "critical point outside bracket")
        tests.append(a)
        left = power(end-a, end, N, False)*prod(abs(a-z) for z in roots)
        ceiling = power(end-a, end, N, True)*prod(max(abs(a-z), abs(b-z)) for z in roots)
        low = min(low, left)
        high = max(high, ceiling)
    require(roots[0] > RADIUS and 0 < low <= high and (high-low)*2**100 <= low,
            "alternating floor too far from the ceiling")

    # Monic interpolation bounds the distance to the exact weighted minimizer.
    for root in roots:
        for x in (root-RADIUS, root+RADIUS):
            distances = [abs(x-t) for t in tests]
            bound = prod(distances)//min(distances)
            require(low*prod(abs(x-z) for z in roots) > 2*(high-low)*bound,
                    "uncertified exceptional root")
    return low, high, tests


def two_site(n, r, Z, up):
    """A directed bound for UNIT^2 times the increasing contact residual."""
    s = n-r
    u, v, t = (power(BASE, Z, j, not up) for j in (r, s, n))
    first = power(r*(UNIT-t)*UNIT, n*v*(UNIT+u), r, up)
    second = power(s*(UNIT-t), n*(UNIT+v), s, up)
    return first*second


def certify(d, q, r, row):
    require(type(row) is dict and set(row) == {"roots", "peaks", "B", "Z"},
            "wrong row fields")
    roots, peaks = row["roots"], row["peaks"]
    require(type(roots) is list and type(peaks) is list and len(roots) == len(peaks) == r,
            "incomplete row")
    B, Z = row["B"], row["Z"]
    require(all(type(t) is int and BASE+1 < t < 2*BASE-2 for t in (B, Z)),
            "invalid scalar grid point")
    n = d*q
    N = n-r
    end = N*GRID
    low, high, _ = enclose(N, roots, peaks)

    # At extrapolation A = end*(1+1/B), use B^r C(A) to clear denominators.
    for upper in (False, True):
        w = B+2 if upper else B-1
        norm = low if upper else high
        lhs = power(w, BASE, n, not upper)*norm*BASE**r
        rhs = UNIT**2*prod(end*BASE+(end-z)*w for z in roots)
        require(lhs > rhs if upper else lhs < rhs, "weighted threshold not bracketed")

    # The full normalized product and every packet carrying a marker peak at 1.
    # The bounds use the largest possible marker, for the actual optimum too.
    b = Q(B+2, BASE+B+2)
    w = b*(roots[-1]+RADIUS)/end
    gain = Q(power(B+2, BASE, q-1, True), UNIT)
    require(w < b and w < Q(1, 2) and gain*max(w, b/q) < 1-w,
            "mixed packet peak test failed")
    require(two_site(n, r, Z-1, True) < UNIT**2 < two_site(n, r, Z+2, False),
            "two-site threshold not bracketed")
    costs = []
    for t, exponent in [(B, q*(d-r)), (Z, r*q*(d-r))]:
        l = power(t-1, BASE, exponent, False)
        h = power(t+2, BASE, exponent, True)
        require(UNIT < l <= h and (h-l)*2**60 <= l, "cost interval too wide")
        costs.append((l, h))
    return tuple(costs)


def winner(costs):
    best = max(range(len(costs)), key=lambda i: costs[i][0])
    other = max((upper for i, (_, upper) in enumerate(costs) if i != best), default=UNIT)
    require(costs[best][0] > other, "maximizer unresolved")
    return best+1, costs[best]


def verify(data):
    require(type(data) is dict and set(data) == {"d", "q", "rows", "version"},
            "bad search record")
    d, q = data["d"], data["q"]
    require(data["version"] == "weighted-1" and type(d) is int and type(q) is int
            and 2 <= d <= 128 and q >= 512 and d*q <= 2**42, "unsupported parameters")
    rows = data["rows"]
    require(type(rows) is list and len(rows) == d//2, "missing candidate count")
    return [certify(d, q, r, row) for r, row in enumerate(rows, 1)]


def decimal(x, digits, up):
    """Outward decimal rounding, without a floating-point conversion."""
    scale = 10**digits
    val = (x.numerator*scale+(x.denominator-1 if up else 0))//x.denominator
    return f"{val//scale}.{val%scale:0{digits}d}"


def show_bounds(lo, hi, digits=28):
    return "["+decimal(lo, digits, False)+", "+decimal(hi, digits, True)+"]"


def describe(d, q, r, row):
    end = (d*q-r)*GRID
    B = row["B"]
    l, h = Q(B-1, BASE), Q(B+2, BASE)
    a, b = l/(1+l), h/(1+h)
    print("B", show_bounds(l, h, 35))
    print("Full norm and mixed packet norms are 1.")
    print("Pure packet norm", show_bounds(Q(power(B-1, BASE, q, False), UNIT),
                                           Q(power(B+2, BASE, q, True), UNIT), 22))
    print("common root", show_bounds(a, b, 35), "multiplicity", d*q-r)
    for i, (x, y) in enumerate(zip(row["roots"], row["peaks"]), 1):
        print("root", i, show_bounds(a*(x-RADIUS)/end, b*(x+RADIUS)/end))
        print("contact", i, show_bounds(a*(y-3-RADIUS)/end, b*(y+3+RADIUS)/end))
    print("Additional contacts are 0 and 1.")
    print("Rational witness B =", l, "with common root", a)
    print("Rational witness pure packet norm is B^"+str(q)+".")
    print("Exact witness cost is B^"+str(q*(d-r))+".")
    for i, z in enumerate(row["roots"], 1):
        print("witness root", i, a*z/end)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record")
    parser.add_argument("--roots", type=int, help="print root intervals for this count")
    parser.add_argument("--all", action="store_true", help="also print each B interval")
    parser.add_argument("--cap", type=int, help="maximize the weighted score through this count")
    args = parser.parse_args()
    data = read(args.record)
    costs = verify(data)
    d, q = data["d"], data["q"]
    cap = len(costs) if args.cap is None else args.cap
    require(1 <= cap <= len(costs), "invalid count cap")
    print("d", d, "q", q, "certified counts", len(costs))
    if args.all:
        for r, item in enumerate(data["rows"], 1):
            B = item["B"]
            print("r", r, "B", show_bounds(Q(B-1, BASE), Q(B+2, BASE), 35))
    for kind, values in zip(("weighted", "two-site"), zip(*costs)):
        r, (l, h) = winner(values[:cap] if kind == "weighted" else values)
        print(kind, "r", r, "amplitude cost", show_bounds(Q(l, UNIT), Q(h, UNIT), 16))
    if args.roots is not None:
        require(1 <= args.roots <= len(costs), "invalid requested count")
        describe(d, q, args.roots, data["rows"][args.roots-1])


if __name__ == "__main__":
    main()
