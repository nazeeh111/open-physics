"""Reproduce the geometry in A purity criterion for complementary correlations.

Run python3 -IB anc/regions.py with Python 3.11 or later. The input
contains every rectangle, in address order. The final column marks
the subset used in the theorem. All tests here concern the geometry.
For the two numerical decisions at a selected address use the Lean files.
"""
import csv
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path

N = 100_000_000
PURITY = F(141, 250)
COUNT = 599
AREA2 = 2636189863484835
FRACTION = F(3, 8)
LIMIT = (1282564733503297, 47)
DIGEST = "dd00091e1d8b1ac756931a5bc2fba5d2d7b380b24ed77bd0cebee66eb6aba136"
BANDS = [(22641509, 40000000), (19500000, 60000000),
         (16000000, 68000000), (15000000, 78000000),
         (12000000, 83000000), (9000000, 88000000)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read():
    path = Path(__file__).with_name("regions.csv")
    fields = ["address", "family", "left", "right", "bottom", "top", "selected"]
    require(sha256(path.read_bytes()).hexdigest() == DIGEST, "wrong CSV version")
    included, omitted = {}, {}
    with path.open(encoding="ascii", newline="") as inp:
        records = csv.DictReader(inp)
        require(records.fieldnames == fields, "header")
        for i, row in enumerate(records):
            require(int(row["address"]) == i < 1753, "address")
            require(row["family"] == ("B" if i < 992 else "T" if i < 1272 else "U"), i)
            l, r, b, t = box = tuple(int(row[k]) for k in fields[2:6])
            require(0 <= l < r and N//5 <= b < t and r*r+t*t < N*N, i)
            require(row["selected"] in ("0", "1"), i)
            dest = included if row["selected"] == "1" else omitted
            dest[i] = box
    require(len(included) == COUNT and len(omitted) == 1753-COUNT, "inventory")
    require(set(range(1272, 1753)) <= included.keys(), "unrestricted rows")
    print("Bounded, tail, unrestricted", sum(i < 992 for i in included),
          sum(992 <= i < 1272 for i in included), 481)
    return included, omitted


def refine(values):
    # Double all edge coordinates to make the midpoints integral.
    edges = sorted(set(values))
    return [2*x for x in edges]+[a+b for a, b in zip(edges, edges[1:])]


def check_sector(selected):
    first = {i: selected[i] for i in range(1272, 1352)}
    xs = refine(x for box in first.values() for x in box[:2])
    zs = refine(z for box in first.values() for z in box[2:])
    require((min(xs), max(xs), min(zs), max(zs)) ==
            (0, 32000000, 50000000, 100000000), "bounding box")
    require(len(xs)*len(zs) == 765, "grid")
    for x in xs:
        for z in zs:
            require(any(2*l <= x <= 2*r and 2*b <= z <= 2*t
                        for l, r, b, t in first.values()), ("hole", x, z))
    require(25*sum((r-l)*(t-b) for l, r, b, t in first.values()) == N*N, "area")
    require([i for i, (l, r, b, t) in first.items()
             if l*75 <= 7*N <= r*75 and b*25 <= 8*N <= t*25] == [1311], "example")
    print("Sector of 80 rectangles, all 765 faces, edges and vertices covered.")


def check_selection(selected, omitted):
    # The minimum uses ordered coordinates even on a diagonal crossing.
    d, i = min((l*l+max(l, b)**2, i) for i, (l, r, b, t) in omitted.items())
    require((d, i) == LIMIT, "first obstruction")
    required = (2*PURITY-1)*N*N
    require(0 < required < d and required < F(851, 1000)*N*N, "purity")
    require(required < (N*1999//2000)**2, "upper height")
    require(all(l*l+max(l, b)**2 >= d for l, r, b, t in omitted.values()), "d-1")
    require(any(l*l+max(l, b)**2 == d for l, r, b, t in omitted.values()), "d")
    boxes = selected | omitted
    require(all(max(l, b) < t for l, r, b, t in boxes.values()), "ordered corner")
    x, _, z, _ = omitted[i]
    z = max(x, z)
    require(x*x+z*z == d and z >= N//5 and d < 851*N*N//1000, "threshold")
    require([j for j, (a, h, u, v) in boxes.items()
             if a <= x < h and u <= z < v] == [i], "exclusive corner")
    for cutoff, count in [(required, 103), (d, 104)]:
        interior = {j for j, (l, r, b, t) in boxes.items()
                    if l*l+max(l, b)**2 < cutoff}
        require(len(interior) == count and interior <= selected.keys(), "open disk")
        print("Rows meeting the open disk", count)
    require(F(1, 2) + F(d, 2*N*N) == F("0.56412823667516485"), "exact purity")
    print("All 1753 half-open comparisons verified for corner", x, z)
    print("Required squared radius in integer units", required)
    print("Smallest omitted squared radius", d, "at address", i)
    for u, v in BANDS:
        require(0 < u <= 23*N//100 and 0 < v <= 88*N//100, "strip limits")
        require(all(l >= u or b >= v for l, r, b, t in omitted.values()), (u, v))
    require(23000000**2+88000000**2 < 851*N*N//1000, "exterior")
    print("All six bands pass the omitted-rectangle test.")


def doubled_area(box):
    l, r, b, t = box

    def square(x):
        return max(x, 0)**2

    return 2*(r-l)*(t-b)-square(r-b)+square(l-b)+square(r-t)-square(l-t)


def trapezoids(box):
    l, r, b, t = box
    points = sorted({l, r} | {y for y in (b, t) if l < y < r})

    def height(x):
        return max(0, t-max(x, b))

    return sum((v-u)*(height(u)+height(v)) for u, v in zip(points, points[1:]))


def check_area(selected):
    pairs = 0
    for (l, r, b, t), (a, h, c, d) in combinations(selected.values(), 2):
        require(r <= a or h <= l or t <= c or d <= b, "interiors overlap")
        pairs += 1
    require(pairs == COUNT*(COUNT-1)//2, "pair count")
    for i, box in selected.items():
        require(doubled_area(box) == trapezoids(box) >= 0, ("integration", i))
    area = sum(map(doubled_area, selected.values()))
    require(area == AREA2, "doubled area")
    total = F(area, 2*N*N)+F(1, 50)
    require(total > FRACTION*F(22, 7)/8, "sector fraction")
    print("Pairs of disjoint interiors", pairs)
    print("Doubled clipped area in integer units", area)
    print("Area including the analytic triangle", total)
    print("Fraction of the sector exceeds", FRACTION)


if __name__ == "__main__":
    selected, omitted = read()
    check_sector(selected)
    check_selection(selected, omitted)
    check_area(selected)
