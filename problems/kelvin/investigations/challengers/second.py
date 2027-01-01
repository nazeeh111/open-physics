"""Independent check of the four quadratic foams. Run python3 -B second.py.

Only the compressed integer charts are inputs. Coordinates are in the original
lattice units. Ordinary u,v polynomials provide derivatives and cone volumes.
The cone determinant is quartic. Integrating u^i v^j gives i!j!/(i+j+2)!,
so 720 clears every such moment and 2160 clears the cone factor 1/3 too.
The area rule is verified on all monomials through degree 24. The JSON rows
give integer bounds for mean full area and total full area by face count,
in units of 1/denominator after scaling each cell to unit volume.

The global incidence tests require triple edges and four-cell vertices.
See certificate.md for the multiplicity argument and the volume transfer.
The last comparison matches oriented cell boundaries, with every face
labelled by its neighbor's face count. The reference is a sum of separate
periods. No joining or optimality claim is made.
"""

import argparse
import gzip
import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import factorial as fac, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

AXES = range(3)
ZERO = (0, 0, 0)
SCALE = 10**15
GRID = 10**8  # raw areas before normalizing the lattice volume


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def times(a, k):
    return tuple(x * k for x in a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in AXES)


def boundary_code(darts, degree):
    """Canonical oriented cell map with a neighbor face count on every face.

    A dart is a directed rim edge. Its two successors are the next dart on
    the oriented face and the reversed edge on the other face. Starting at
    each possible root, number darts in order first reached, following the
    two successors in that order. Equal tables give a bijection preserving
    both successors and every label. Taking the minimum removes root choice.
    """
    index = {d: i for i, d in enumerate(darts)}
    rows = []
    for (u, m, v), (along, site) in darts.items():
        across = v, m, u
        assert across in index, "unpaired rim"
        rows.append((degree[site], index[along], index[across]))

    def table(root):
        number = [-1]*len(rows)
        number[root] = 0
        order = [root]
        code = []
        for i in order:
            label, along, across = rows[i]
            for j in (along, across):
                if number[j] < 0:
                    number[j] = len(order)
                    order.append(j)
            code.append((label, number[along], number[across]))
        assert len(order) == len(rows), "disconnected cell"
        return tuple(code)

    return min(table(root) for root in range(len(rows)))


def mesh(doc):
    """Check both lifted directed rims and the global incidences on the torus."""
    def triple(p):
        assert len(p) == 3 and all(type(x) is int for x in p)
        return tuple(p)

    lattice = list(map(triple, doc["periods"]))
    assert len(lattice) == 3
    dual = [cross(lattice[i-2], lattice[i-1]) for i in AXES]
    det = dot(lattice[0], dual[0])
    assert det > 0

    def translation(offset):
        return tuple(dot(column, offset) for column in zip(*lattice))

    def lift(p):
        return translation([dot(p, row) // det for row in dual])

    sites = list(map(triple, doc["sites"]))
    n = len(sites)
    assert n and len({sub(p, lift(p)) for p in sites}) == n
    rims = [{} for _ in sites]
    vertices, edges = defaultdict(list), defaultdict(list)
    neighbors = [[] for _ in sites]
    labels = set()
    walls = []
    for k, (i, j, a, b, c, center, ring) in enumerate(doc["faces"]):
        assert type(i) is type(j) is int and 0 <= i < n and 0 <= j < n
        offset = triple((a, b, c))
        h = translation(offset)
        label = min((i, j, offset), (j, i, times(offset, -1)))
        assert (i != j or h != ZERO) and label not in labels
        labels.add(label)
        x, y = sites[i], add(sites[j], h)
        center = triple(center)
        ring = [tuple(map(triple, r)) for r in ring]
        assert len(ring) >= 3 and len({u for u, _, _ in ring}) == len(ring)
        triangles, cycle = [], []
        for (u, cu, m), (v, cv, _) in zip(ring, ring[1:] + ring[:1]):
            cycle.append((u, m, v))
            # Use one common lattice shift for a point and both incident sites.
            t = lift(u)
            vertices[sub(u, t)].append(tuple(sorted((sub(x, t), sub(y, t)))))
            t = lift(m)
            key = (sub(m, t), *sorted((sub(u, t), sub(v, t))))
            edges[key].append(tuple(sorted((sub(x, t), sub(y, t)))))
            triangles.append(interpolate(center, u, v, cu, cv, m))
        opposite = [(sub(v, h), sub(m, h), sub(u, h)) for u, m, v in reversed(cycle)]
        for owner, other, loop in ((i, j, cycle), (j, i, opposite)):
            for edge, along in zip(loop, loop[1:] + loop[:1]):
                assert edge not in rims[owner], "repeated directed edge"
                rims[owner][edge] = along, other
        walls.append((i, j, x, y, triangles))
        neighbors[i].append((j, k, -1))
        neighbors[j].append((i, k, 1))

    degree = list(map(len, neighbors))
    shapes = Counter()
    for i, darts in enumerate(rims):
        valence = Counter(u for u, _, _ in darts)
        assert valence and set(valence.values()) == {3}
        assert len(valence) - len(darts)//2 + degree[i] == 2
        shapes[degree[i], boundary_code(darts, degree)] += 1

    for groups, size in ((vertices, 4), (edges, 3)):
        for pairs in groups.values():
            points = sorted({p for pair in pairs for p in pair})
            assert len(points) == size and sorted(pairs) == list(combinations(points, 2))
    assert len(vertices) - len(edges) + len(walls) == n
    return det, walls, neighbors, len(vertices), len(edges), shapes


# A polynomial maps (i, j) to the coefficient of u**i v**j.
def interpolate(center, u, v, cu, cv, uv):
    """Quadratic through the three corner values and three edge midpoint values."""
    return [
        {(0, 0): z, (1, 0): 4*a - 3*z - x, (0, 1): 4*b - 3*z - y,
         (2, 0): 2*(z + x - 2*a), (0, 2): 2*(z + y - 2*b),
         (1, 1): 4*(m + z - a - b)}
        for z, x, y, a, b, m in zip(center, u, v, cu, cv, uv)
    ]


def derivative(p, axis):
    if axis == 0:
        return {(i-1, j): i*x for (i, j), x in p.items() if i}
    return {(i, j-1): j*x for (i, j), x in p.items() if j}


def products(terms):
    result = defaultdict(int)
    for a, b, sign in terms:
        for (i, j), x in a.items():
            for (r, s), y in b.items():
                result[i+r, j+s] += sign*x*y
    return result


def jacobian(p):
    u = [derivative(q, 0) for q in p]
    v = [derivative(q, 1) for q in p]
    return [products(((u[i-2], v[i-1], 1), (u[i-1], v[i-2], -1))) for i in AXES]


def powers(degree):
    return [(i, j) for i in range(degree + 1) for j in range(degree + 1 - i)]


# Degree-four Bernstein coefficients times 24, by homogenizing ordinary
# monomials with (lambda_0 + u + v)**(4-r-s) and expanding.
BASIS = [
    [((r, s), fac(4-r-s) * (fac(i)//fac(i-r)) * (fac(j)//fac(j-s)))
     for r in range(i + 1) for s in range(j + 1)]
    for i, j in powers(4)
]
MOMENT = {(i, j): fac(i)*fac(j)*720//fac(i+j+2) for i, j in powers(4)}


def bernstein24(p):
    return [sum(c * p.get(e, 0) for e, c in row) for row in BASIS]


def cone(p, normal, site, sign):
    """Positive oriented cone. Return 2160 times its volume."""
    radial = [q.copy() for q in p]
    for q, x in zip(radial, site):
        q[0, 0] -= x
    det = products((q, r, sign) for q, r in zip(radial, normal))
    assert min(bernstein24(det)) > 0, "nonpositive cone coefficient"
    return sum(MOMENT[e] * x for e, x in det.items())


def flux(normal):
    """120 times the integral of (1-u-v) times the oriented area vector."""
    return tuple(sum(x * (120*fac(i)*fac(j)//fac(i+j+3)) for (i, j), x in p.items())
                 for p in normal)


def transfers(det, walls, neighbors):
    """Use the first breadth-first parent in input order and solve from leaves."""
    n = len(neighbors)
    volumes = [0]*n
    initial, gradients = [], []
    for i, j, x, y, patches in walls:
        left = right = 0
        g = ZERO
        for p in patches:
            normal = jacobian(p)
            left += cone(p, normal, x, 1)
            right += cone(p, normal, y, -1)
            g = add(g, flux(normal))
        initial.append((left, right))
        gradients.append(g)
        volumes[i] += left
        volumes[j] += right
    assert sum(volumes) == 2160*det

    parent = {0: None}
    order = [0]
    for i in order:
        for j, k, sign in neighbors[i]:
            if j not in parent:
                parent[j] = i, k, sign
                order.append(j)
    assert len(order) == n
    need = [2160*det - n*v for v in volumes]
    offsets = [ZERO]*len(walls)
    for j in reversed(order[1:]):
        i, k, sign = parent[j]
        g = gradients[k]
        axis = max(AXES, key=lambda a: abs(g[a]))
        assert g[axis]
        # One displacement t changes the child's scaled volume by
        # sign * (2160/120) * t * g[axis].
        t = Fraction(need[j], 18*n*sign*g[axis])
        offsets[k] = tuple(t if a == axis else 0 for a in AXES)
        need[i] += need[j]
    assert need[0] == 0
    return initial, gradients, offsets


def displace(p, shift, den):
    """Clear the denominator of P + shift*(1-u-v), which fixes the entire rim."""
    result = []
    for q, v in zip(p, shift):
        delta = v * den
        assert delta.denominator == 1
        r = {e: k*den for e, k in q.items()}
        r[0, 0] += delta.numerator
        r[1, 0] -= delta.numerator
        r[0, 1] -= delta.numerator
        result.append(r)
    return result


# For |J|^2/q^2 - 1 = x, integrate the Taylor polynomial of sqrt(1+x)
# through x^6. Its degree in (u,v) is at most 24. The next coefficient
# has magnitude 33/2048 and all subsequent magnitudes decrease.
DEGREE = 24
TAYLOR = (1024, 512, -128, 64, -40, 28, -21)


@lru_cache(maxsize=1)
def triangle_rule():
    """Construct rational weights at (i/24,j/24) and prove all 325 moments.

    For a+b+c=d the cardinal polynomial at barycentric node (a,b,c)/d
    is the product of binom(d*lambda_i, k_i) for k=(a,b,c). At any other
    grid point at least one factor vanishes. Integrate by the formula
    integral(lambda^alpha) = product(alpha_i!) / (sum(alpha_i)+2)!.
    Signed weights are used only on the polynomial, never on its error.
    """
    d = DEGREE
    common = fac(d)*fac(d+2)
    falling = [[1]]
    for k in range(d):
        row = falling[-1]
        falling.append([d*a - k*b for a, b in zip([0] + row, row + [0])])
    terms = [[(i, c*fac(i)) for i, c in enumerate(p) if c] for p in falling]
    ratios = [common//fac(k+2) for k in range(d+1)]

    def weight(i, j):
        k = d-i-j
        total = sum(x*y*z*ratios[a+b+c] for a, x in terms[i]
                    for b, y in terms[j] for c, z in terms[k])
        q, r = divmod(total, fac(i)*fac(j)*fac(k))
        assert r == 0
        return q

    rows = [[weight(i, j) for j in range(d+1-i)] for i in range(d+1)]
    for r, s in powers(d):
        value = sum(w*i**r*j**s for i, row in enumerate(rows) for j, w in enumerate(row))
        assert value*fac(r+s+2) == common*d**(r+s)*fac(r)*fac(s)
    return rows, common


def integrate(poly, divisor):
    """Integrate T_6(poly/divisor) exactly, clearing the grid denominators."""
    rows, common = triangle_rule()
    d = DEGREE
    h = divisor*d**4
    a, b, c, e, f, g, k = (x*h**(6-m) for m, x in enumerate(TAYLOR))
    total = 0
    for i, row in enumerate(rows):
        # At fixed u=i/d, d^4 poly(i/d,j/d) is a quartic in j.
        p, q, r, s, t = (sum(poly[l, m]*i**l*d**(4-l-m) for l in range(5-m))
                         for m in range(5))
        for j, w in enumerate(row):
            z = (((t*j+s)*j+r)*j+q)*j+p
            total += w*((((((k*z+g)*z+f)*z+e)*z+c)*z+b)*z+a)
    return Fraction(total, common*1024*h**6)


def area(normal, den):
    squared = products((p, p, 1) for p in normal)
    coefficients = bernstein24(squared)
    lo, hi = min(coefficients), max(coefficients)
    q = isqrt((lo + hi)//48)
    assert q > 0
    h = 24*q*q
    rho = Fraction(max(abs(lo-h), abs(hi-h)), h)
    assert rho < 1
    squared[0, 0] -= q*q
    value = integrate(squared, q*q)
    # Bound the entire tail on the continuous triangle of area 1/2.
    error = 33*rho**7 / (4096*(1-rho))
    assert value > error
    return ((value-error)*(q*GRID)//den**2,
            (value+error)*(q*GRID)//den**2 + 1, rho)


def scaled_floor(value, det, n, count):
    """Floor SCALE * value/GRID * (n/det)^(2/3) / count by cubing."""
    x = (value*SCALE)**3 * n*n
    y = (GRID*count)**3 * det*det
    left, right = 0, 1 << (((x//y).bit_length()+2)//3)
    while right-left > 1:
        m = (left+right)//2
        if m**3*y <= x:
            left = m
        else:
            right = m
    assert left**3*y <= x < (left+1)**3*y
    return left


def verify(doc):
    det, walls, neighbors, vertices, edges, shapes = mesh(doc)
    n = len(neighbors)
    initial, gradients, offsets = transfers(det, walls, neighbors)
    degree = list(map(len, neighbors))
    volumes = [0]*n
    lows, highs = Counter(), Counter()
    worst = Fraction(0)
    for k, (i, j, x, y, patches) in enumerate(walls):
        shift = offsets[k]
        den = max(t.denominator for t in shift)  # at most one nonzero component
        left = right = 0
        for patch in patches:
            p = displace(patch, shift, den)
            normal = jacobian(p)
            left += cone(p, normal, times(x, den), 1)
            right += cone(p, normal, times(y, den), -1)
            lower, upper, rho = area(normal, den)
            worst = max(worst, rho)
            for cell in (i, j):
                lows[degree[cell]] += lower
                highs[degree[cell]] += upper
        delta = 18*dot(shift, gradients[k])
        left, right = Fraction(left, den**3), Fraction(right, den**3)
        assert left == initial[k][0]+delta and right == initial[k][1]-delta
        volumes[i] += left
        volumes[j] += right
    assert all(v*n == 2160*det for v in volumes)

    def bounds(lo, hi, count=1):
        return [scaled_floor(lo, det, n, count), scaled_floor(hi, det, n, count)+1]

    lo, hi = bounds(sum(lows.values()), sum(highs.values()), n)
    sides = Counter(len(w[-1]) for w in walls)
    assert sum(s*k for s, k in sides.items()) == 3*edges
    return dict(
        cells=n, vertices=vertices, edges=edges, faces=len(walls), triangles=3*edges,
        types=Counter(degree), sides=sides,
        hexagons_15_15=sum(degree[i] == degree[j] == 15 and len(p) == 6
                           for i, j, _, _, p in walls),
        neighbors_15_of_12=Counter(sum(degree[j] == 15 for j, _, _ in row)
                                   for row in neighbors if len(row) == 12),
        max_degree=6, max_relative_millionths=10**6*worst//1 + 1,
        denominator=SCALE, lower=lo, upper=hi,
        areas_by_type={s: bounds(lows[s], highs[s]) for s in lows},
    ), shapes


def decimal(x):
    return f"{'-' if x < 0 else ''}{abs(x)//SCALE}.{abs(x)%SCALE:015d}"


def compare(records, boundaries):
    """Only compare sums of separate periods. No physical joining is assumed."""
    a, p, c, b = records

    def interval(label, low, high):
        assert low <= high
        print(f"{label}  [{decimal(low)}, {decimal(high)}]")

    def matched(left, right):
        for key in ("types", "sides"):
            assert left[key] == sum((r[key] for r in right), Counter())
        for key in ("cells", "vertices", "edges", "faces", "triangles"):
            assert left[key] == sum(r[key] for r in right)

    assert [r["cells"] for r in (a, p, c, b)] == [8, 15, 30, 122]
    matched(c, [p, p])
    interval("Parallel minus crossing per cell",
             p["lower"]-c["upper"], p["upper"]-c["lower"])
    for s in sorted(c["types"]):
        lo, hi = c["areas_by_type"][s]
        u, v = p["areas_by_type"][s]
        interval(f"Crossing minus two parallel periods, {s}-faced cells", lo-2*v, hi-2*u)

    for label, r in (("30-cell crossing", c), ("Parallel", p)):
        interval(f"{label} excess over A15 per triangle pair",
                 15*(r["lower"]-a["upper"]), 15*(r["upper"]-a["lower"]))

    # A15 and the narrow strip also give two exact matches to the 122-cell
    # composition. These are different from the wider-strip numerical test.
    def difference(label, reference):
        matched(b, reference)
        interval(f"122-cell total minus {label}",
                 b["cells"]*b["lower"] - sum(r["cells"]*r["upper"] for r in reference),
                 b["cells"]*b["upper"] - sum(r["cells"]*r["lower"] for r in reference))

    difference("four A15 periods and six parallel periods", [a]*4 + [p]*6)
    difference("four A15 periods and three 30-cell crossings", [a]*4 + [c]*3)

    # This third reference matches the complete multiset of labelled cell
    # maps. Compare the tables themselves, without reducing them to hashes.
    sa, sp, sc, sb = boundaries
    assert sb == sum([sa]*4 + [sp]*4 + [sc], Counter())
    print("Oriented boundaries labelled by neighbor face count, in canonical order")
    print("Type  Faces    S   ST   Cross-30   Cross-122   4S + 4ST + Cross-30")
    for i, shape in enumerate(sorted(sb), 1):
        x, y, z, w = (table[shape] for table in boundaries)
        print(f"{i:4}  {shape[0]:5} {x:4} {y:4} {z:10} {w:11} {4*x+4*y+z:20}")
    difference("four A15 periods, four parallel periods and one 30-cell crossing",
               [a]*4 + [p]*4 + [c])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", default=Path(__file__).parent,
                        help="directory of the four integer charts (default: next to this script)")
    root = parser.parse_args().directory
    records, boundaries = [], []
    for tag in ("S", "ST", "cross-1-1", "cross-3-3"):
        name = tag + ".json.gz"
        with gzip.open(root / name, "rt", encoding="utf-8") as stream:
            record, shapes = verify(json.load(stream))
        print(name, json.dumps(record, sort_keys=True), flush=True)
        records.append(record)
        boundaries.append(shapes)
    compare(records, boundaries)


if __name__ == "__main__":
    main()
