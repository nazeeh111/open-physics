#!/usr/bin/env python3
"""Exact scalar, chord and incidence checks for the conditional material estimate."""

import argparse
import json
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, pairwise, permutations, product
from math import factorial, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / "references" / "goal_b_coercivity_cert.json"
DIGEST = "1a70abe424ed1fc6c62d67a3ddcd033a5ab9e1552e4cf2f7859cec071e2584bc"
# Entries 0, 1, 2 and 5 in jet_qd4_hex, read as exact dyadics.
LIMBS = [
    [
        "0x1.47a0850346fc9p-1",
        "-0x1.d8cbf7e22e3a5p-55",
        "-0x1.12ffff70555a4p-109",
        "-0x1.09a80989181dap-163",
    ],
    [
        "0x1.2bf90787901f2p-2",
        "-0x1.59f7bf30d20b1p-58",
        "0x1.05c63fc3c91dep-117",
        "0x1.7a47f30278900p-173",
    ],
    [
        "0x1.a1d664e25746bp-2",
        "-0x1.73ae0704e47c4p-56",
        "0x1.2dc4a5ae62630p-110",
        "0x1.4227b875ee8dep-164",
    ],
    [
        "0x1.5461b79eb4f51p-3",
        "-0x1.bcdd660153fb3p-57",
        "-0x1.b3ebca36fd28ep-111",
        "-0x1.3cd1e23d71bd6p-165",
    ],
]
AREAS = [
    (F(".43801317402927"), F(".43801317403525")),
    (F(".30522875295197"), F(".30522875296525")),
    (4 * F(".1381479051899790"), 4 * F(".1381479051899791")),
]
SLOPES = [F(".11"), F(".175"), F(0)]
R = F(".14")
Z = F("1.02")
H = F(".23")
RAD = F(".55")
CONE = F(".05")
PI_LO = F("3.14")
PI_HI = F(22, 7)


def read(path, digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest, path.name
    return json.loads(raw, parse_float=F)


def sources(repo, cert):
    """Check the numbers actually extracted from the pinned upstream JSON."""

    def load(name):
        return read(repo / name, cert["pins"][name])

    jets = load("structures/certificates/s20v2_a15_rect48_y3reg_surrogate.json")
    assert [jets["jet_qd4_hex"][j] for j in (0, 1, 2, 5)] == LIMBS
    master = read(
        repo / "research_v2/cert/goal_a_master_cert.json", cert["master_sha256"]
    )
    assert master["pins"] == cert["pins"]
    assert master["closure_direct"]["r_exist_upper"] <= F(cert["bridge"]["r_exist"])
    curves = load("research_v2/cert/c1_curves_cert.json")
    for key in ("a", "b", "2", "12", "24", "8"):
        assert curves["geometry"][key]["dev"] < CONE
    bulk = load("research_v2/cert/c1_bulk_cert.json")
    for i, key in enumerate(("F1", "F2")):
        values = bulk["faces"][key]["upper"]
        assert values["p"] < SLOPES[i]
        assert values["d^.36_Hess"] < F(".23")
    for i, key in enumerate(("A1", "A2", "A3_quarter")):
        factor = 4 if i == 2 else 1
        lo, hi = (factor * F(v) for v in bulk["combined"][key])
        assert AREAS[i][0] <= lo <= hi <= AREAS[i][1]
    panel_checks(curves, cert)
    print("Upstream hashes and extracted numbers agree for four files.")


def panel_checks(curves, cert):
    """Screen the independent prefix, suffix and speed enclosures on the two meshes."""
    knots = list(map(F, cert["knots"]))
    arcs = {tuple(key): tuple(map(F, row)) for key, row in cert["robin"]}
    assert knots[0] == 0 and knots[-1] == 1 and len(knots) == 21
    assert all(a + b == 1 for a, b in zip(knots, reversed(knots)))
    assert all(a < b for a, b in pairwise(knots))

    def bounds(row):
        p, dp, q, dq = (F(x, 10**40) for x in row[2:6])
        return p, p + dp, q, q + dq

    def param(row):
        return row[0] * F(2) ** row[1]

    s = vertices()[0][1][0]
    axis2 = 3 * (F(".5") - s) ** 2
    count = common = 0
    for k, name in (("8", None), ("12", "12"), ("24", "24"), ("48", "a")):
        rows = curves["tables"][k]
        l, h = map(F, curves["branches"][k]["length"])
        assert len(rows) == cert["panels"][k] + 1 and 0 < l <= h
        assert param(rows[0]) == 0 and param(rows[-1]) == 1
        if k == "8":
            assert l * l <= 4 * axis2 <= h * h
        reach = (l / 2, h / 2) if k in ("8", "12") else (F(0), F(0))
        for left, right in pairwise(rows):
            a, b = param(left), param(right)
            assert 0 <= a < b <= 1
            x, y, z, t = bounds(left)
            u, v, w, r = bounds(right)
            assert x <= y and z <= t and u <= v and w <= r
            low, high = max(F(0), u - y, z - r), min(v - x, t - w)
            assert 0 < low <= high, (k, a, "length increments")
            if k == "8":
                assert low**2 <= (b - a) ** 2 * axis2 <= high**2
            elif left[6] != "T":
                p, q = left[8:10]
                assert 0 < p <= q
                total_lo = total_hi = F(0)
                for j, (i0, i1) in enumerate(pairwise(knots)):
                    width = min(b, i1) - max(a, i0)
                    if width <= 0:
                        continue
                    pl, qh = p, q
                    if (name, j) in arcs:
                        _, _, vl, vh = arcs[name, j]
                        pl, qh = max(p, vl), min(q, vh)
                        assert pl <= qh, (k, a, j, "speed")
                        common += 1
                    total_lo += width * pl
                    total_hi += width * qh
                low, high = max(low, total_lo), min(high, total_hi)
            else:
                assert b == 1 or (a == 0 and k != "12")
            assert low <= high, (k, a, "integrated speeds")
            a0, a1 = max(x, l - t, reach[0]), min(y, h - z, reach[1])
            assert a0 <= a1
            reach = max(u, l - r, a0 + low), min(v, h - w, a1 + high)
            assert reach[0] <= reach[1], (k, a, "reachable lengths")
            count += 1
        assert max(l, reach[0]) <= min(h, reach[1])
    assert count == 5384
    print(
        "Arclength consistency on",
        count,
        "panels including",
        common,
        "regular overlaps.",
    )


def radical(x, n=2):
    """Rational upper enclosure with an integer certificate."""
    x = F(x)
    assert x >= 0 and n >= 2
    scale = 10**18
    target = x.numerator * scale**n // x.denominator
    if n == 2:
        hi = isqrt(target) + 1
    else:
        lo, hi = 0, 1 << (target.bit_length() // n + 1)
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if mid**n > target:
                hi = mid
            else:
                lo = mid
    assert F(hi - 1, scale) ** n <= x < F(hi, scale) ** n
    return F(hi, scale)


def power(x, k):
    return radical(x**k, 25)


def show(x, lower=False, digits=7):
    assert x >= 0
    scale = 10**digits
    value = (x * scale) // 1 if lower else -((-x * scale) // 1)
    return f"{value // scale}.{value % scale:0{digits}d}"


def vertices():
    a, b, s, p = (sum(F(float.fromhex(t)) for t in row) for row in LIMBS)
    assert F(".16") < p - F("5e-8") < p + F("5e-8") < F(".17")
    assert F(".63989") < a < F(".63990")
    assert F(".29294") < b < F(".29295")
    assert F(".40804") < s < F(".40805")
    z, o = F(0), F(1)
    A, B, D, U = (z, b, a), (a, z, b), (z, o / 2, o), (s, s, s)

    def mirror(v):
        x, y, t = v
        return x, -y, t

    def half(v):
        x, y, t = v
        return 1 - t, 1 - y, 1 - x

    def reflect(v):
        x, y, t = v
        return x, y, 2 - t

    return [
        (A, U, B, mirror(U), mirror(A)),
        (D, A, U, half(U), half(A)),
        (mirror(A), A, D, reflect(A), reflect(mirror(A)), mirror(D)),
    ]


def project(i, xyz):
    x, y, z = xyz
    return (
        ((z - 2 * x) / 5, y, (x + 2 * z) / 5),
        ((z - x) / 2, (F("1.5") - x - y - z) / 3, (-x + 2 * y - z) / 6),
        (y, z - 1, x),
    )[i]


def diff(p, q):
    return p[0] - q[0], p[1] - q[1]


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


def geometry():
    # In unnormalised frames the two planar weights and the normal weight
    # are integers. The choice of centers here is independent of the weld.
    weights = [(5, 1, 5), (2, 3, 6), (1, 1, 1)]
    centers = [F("-.018"), F(".212"), F(0)]
    feet = [F(0), F(".25"), F(0)]
    jumps = [radical(F(5, 4)), radical(F(3, 2)), F(1)]
    assert F("2.45") ** 2 > 6
    assert sum(
        (-1) ** j * F("2.7") ** (2 * j) / factorial(2 * j) for j in range(9)
    ) < -F(".9")
    for i, cycle in enumerate(vertices()):
        g, h, k = weights[i]

        def dot(p, q, g=g, h=h):
            return g * p[0] * q[0] + h * p[1] * q[1]

        def norm(p):
            return radical(dot(p, p))

        pts = [project(i, point) for point in cycle]
        n = len(pts)
        alpha = CONE if i < 2 else F("2.45") * CONE
        co = 1 - alpha**2 / 2
        support, radius, perimeter = F(1), F(0), F(0)
        height = F(0)
        for j, x in enumerate(pts):
            y = pts[(j + 1) % n]
            edge = diff(y, x)
            for w in pts[:j]:
                assert dot(diff(w, x), diff(w, x)) > F(".31") ** 2
            L = norm(edge)
            assert dot(edge, edge) > F(".31") ** 2
            prev = diff(pts[j - 1], x)
            assert dot(prev, edge) < 0
            assert dot(prev, edge) ** 2 < F(".81") * dot(prev, prev) * dot(edge, edge)
            for m, w in enumerate(pts):
                if m in (j, (j + 1) % n):
                    continue
                delta = det(edge, diff(w, x))
                assert delta > 0
                assert g * h * delta**2 > ((F(".21") + alpha * L / (2 * co)) * L) ** 2
            perimeter += L / co
            a, b = diff(x, (centers[i], 0)), diff(y, (centers[i], 0))
            mid = tuple((u + v) / 2 for u, v in zip(a, b))
            radius = max(radius, norm(a), norm(mid) + alpha * L / (2 * co))
            numerator = det(a, edge)
            assert numerator > 0
            d = numerator * (radical(g * h) - F(1, 10**18)) / L
            parallel = max(abs(dot(a, edge)), abs(dot(b, edge))) / (L - F(1, 10**18))
            support = min(support, d * co - alpha * parallel / co)
            if i < 2:
                # Every point of this projected arc is within half its
                # length of a vertex in the projected length metric.
                assert L / co < F(".600")
                if i == 0:
                    # Normal distances to either of the two sites.
                    end = max(
                        radical(k * x[2] ** 2),
                        jumps[i] - (radical(k * x[2] ** 2) - F(1, 10**18)),
                    )
                    assert x[2] > 0
                else:
                    end = jumps[i] / 2 + radical(k * x[2] ** 2)
                height = max(height, end)
        print(
            f"F{i + 1} support >= {show(support, True)}, radius <= {show(radius)}, perimeter <= {show(perimeter)}"
        )
        assert support >= H and radius < (F(".45") if i < 2 else RAD)
        if i < 2:
            assert perimeter < 3
            # The full projected area is bounded by the graph area.
            assert AREAS[i][1] < PI_LO * F(".38") ** 2
            height += SLOPES[i] * (F(".30") + F(".38"))
        else:
            height = F(".5")
        planar = radius + abs(centers[i] - feet[i]) * radical(g)
        spatial = radical(planar**2 + height**2)
        assert spatial + F(".00001") < F("1.02")
        lower = jumps[i] - F(1, 10**18) - height
        # Normal motion costs at most 2e-7 and positions move by <1e-5.
        assert (lower - SLOPES[i] * planar) / Z - F(".000011") > F(".35")
        print(
            f"F{i + 1} distance to either incident site <= {show(spatial + F('.00001'))} including transport"
        )


def incidence():
    # Every transformation is applied to actual endpoints and actual
    # chamber lifts, including the negative x lift across the mirror.
    o = F(0)
    sites = [
        tuple(F(int(c), 4) for c in string)
        for string in ("000", "444", "204", "604", "420", "460", "042", "046")
    ]
    labels = [
        (sites[0], sites[2]),
        (sites[2], sites[6]),
        ((-F(".5"), o, F(1)), sites[2]),
    ]

    def mod(pt):
        return tuple(x % 2 for x in pt)

    def shift(pt, s):
        return tuple(x + y for x, y in zip(pt, s))

    def delta(p, q):
        return tuple(x - y for x, y in zip(p, q))

    def rotate(seq):
        idx = seq.index(min(seq))
        return seq[idx:] + seq[:idx]

    def directed(cycle):
        return list(zip(cycle, cycle[1:] + cycle[:1]))

    def connected(directions):
        graph = defaultdict(set)
        for x, y in directions:
            graph[x].add(y)
            graph[y].add(x)
        visited, todo = set(), {next(iter(graph))}
        while todo:
            v = todo.pop()
            visited.add(v)
            todo.update(graph[v] - visited)
        return visited == set(graph)

    faces = set()
    models = vertices()
    for perm in permutations(range(3)):
        bit = sum(perm[i] > perm[j] for i, j in combinations(range(3), 2)) % 2
        for signs in product((-1, 1), repeat=3):

            def transform(p, signs=signs, perm=perm, bit=bit):
                return tuple(signs[i] * p[perm[i]] + bit for i in range(3))

            det_sign = (-1) ** bit * signs[0] * signs[1] * signs[2]
            assert {mod(transform(p)) for p in sites} == set(sites)
            for f, (first, second) in enumerate(labels):
                u, v = transform(first), transform(second)
                co = tuple(map(transform, models[f]))
                if det_sign * (-1 if f < 2 else 1) < 0:
                    co = co[::-1]
                if mod(u) > mod(v):
                    u, v, co = v, u, co[::-1]
                assert mod(u) < mod(v)
                s = delta(mod(u), u)
                faces.add(
                    (f, mod(u), shift(v, s), rotate(tuple(shift(p, s) for p in co)))
                )
    assert Counter(f for f, *_ in faces) == {0: 24, 1: 24, 2: 6}
    around = defaultdict(list)
    links = defaultdict(list)
    cells = defaultdict(list)
    for f, u, v, co in faces:
        cells[u].append(co)
        cells[mod(v)].append(tuple(shift(p, delta(mod(v), v)) for p in co[::-1]))
        for j, point in enumerate(co):
            # Normalize at the endpoint, retaining exact relative lifts.
            s = delta(mod(point), point)
            a, b = shift(u, s), shift(v, s)
            before, after = shift(co[j - 1], s), shift(co[(j + 1) % len(co)], s)
            links[mod(point)].append((frozenset((before, after)), frozenset((a, b))))
            for z in (before, after):
                if mod(point) < mod(z):
                    around[mod(point), z].append((f, a, b))
    assert len(links) == 46 and len(around) == 92 and set(cells) == set(sites)
    assert Counter(
        tuple(sorted(f for f, _, _ in rows)) for rows in around.values()
    ) == {(0, 0, 1): 48, (0, 0, 2): 12, (1, 1, 2): 24, (1, 1, 1): 8}
    for rows in around.values():
        chambers = {u for _, a, b in rows for u in (a, b)}
        assert len(rows) == len(chambers) == 3
        assert len({frozenset((a, b)) for _, a, b in rows}) == 3
    for rows in links.values():
        for pairs in zip(*rows):
            assert len(set(pairs)) == len(pairs) == 6
            assert len(set().union(*pairs)) == 4
    for j, site in enumerate(sites):
        walls = cells[site]
        edges = Counter(x for co in walls for x in directed(co))
        assert connected(edges)
        assert all(n == edges[y, x] == 1 for (x, y), n in edges.items())
        degree = Counter(x for x, y in edges)
        assert set(degree.values()) == {3}
        expected = (20, 30, 12) if j < 2 else (24, 36, 14)
        assert (len(degree), len(edges) // 2, len(walls)) == expected
    upper = (
        24 * radical(F(5, 4)) * F(".438015")
        + 24 * radical(F(3, 2)) * F(".305230")
        + 6 * F(".552594")
    )
    assert upper / 24 < F("1.003")
    print("46 vertex links, 92 triple arcs, 54 walls, 8 oriented chamber spheres")
    print("Degree upper bound", show(upper / 24))


def material(cert):
    bridge = {key: F(value) for key, value in cert["bridge"].items()}
    r = bridge["r_exist"]
    assert r == F("4.502612e-8")
    # From divergence against the position measured from the star disk.
    P = F(".45")
    T2 = (R + radical(R**2 + P**2)) / H
    assert T2 < F("2.66")
    assert 8 * F(".354") ** 2 > 1
    C4 = radical(F(".354") * (1 + T2))
    assert radical(R) * C4**2 < F(".49")
    Ct = radical(T2)
    disk = PI_LO * H**2
    dist = radical(P**2 + H**2 / 2)
    # Low-order weighted terms and jets are disjoint from the Hessian terms.
    low = (R**3 + PI_HI * R**2) / disk
    high = 4 * dist**2 * C4**2 * radical(1 / disk)
    grad = radical(low + high)
    value = radical((R**5 + PI_HI * R**2 * (1 + R**2)) / disk) + dist * grad
    print("Material norm factors for derivative and value <=", show(grad), show(value))
    assert grad < 2 and value < F("2.8")
    e = grad * r
    assert e / (1 - e) < F("2e-7")
    flat = (value + RAD * grad) * r / H
    assert flat > e and flat * (RAD + H) / H < 1
    assert value * r < F(".00001")
    for slope in SLOPES[:2]:
        assert (slope + e) / (1 - e) < slope + F(".001")
    j = 2 * flat + flat**2
    gd = 2 * flat / (1 - flat)
    assert j < bridge["j"] and gd < bridge["G_relative"]
    # Area and normal hypotheses of directions.md.
    target = [(".438010", ".438015"), (".305220", ".305230"), (".552580", ".552594")]
    for (a, b), (lo, hi) in zip(AREAS, target):
        assert F(lo) < (1 - j) * a <= (1 + j) * b < F(hi)
    # Norms of the center graph Hessian from the clipped bound.
    z = F(".23")
    assert 1 / (1 - F(".10") ** 2 / 2) < F("1.01")
    bulk = z * radical(
        F(".45") * power(R, -36) + 5 * PI_HI * power(R, 14) / F(".56"), 4
    )
    edge = z * radical(3 * power(R, -18) + 10 * F("1.01") * power(R, 7) / F(".28"))
    q = 1 / (1 - e)
    assert (F("1.7") + 6 * q * e) ** 2 < 3
    da = q * q * C4 * r + 3 * q**3 * e * bulk
    dk = q * q * Ct * r + 5 * q**3 * e * edge
    lb = Z * ((1 + e) ** 2 * da * (2 * bulk + da) + (2 * e + e**2) * bulk**2)
    le = Z * radical(8) * ((1 + e) * dk + e * edge)
    t, a, b = 12, 2 / H, RAD / H
    b4 = F(".354") * (a / t**2 + (1 + b) / t)
    b6 = F(".354") * b4 * (a / t + 3 * (1 + b))
    bt = radical(a * b4**2 + 4 * b * b6)
    loss = lb * b4 + le * bt
    eg, em = gd + Z * loss, t * t * loss
    vol = j * radical(2 * 14 * F(".56"))
    for name, bound in (
        ("j", j),
        ("G_relative", gd),
        ("eps_grad", eg),
        ("eps_mass", em),
        ("eps_vol", vol),
    ):
        print(name, "<=", show(bound, digits=12))
        assert bound < bridge[name], name


def caps(cert):
    # The only geometrical inputs here are chord and slope cones.
    assert Z**2 > 1 + max(SLOPES) ** 2
    assert (1 - F(".1") ** 2 / 2) / Z > F(".97")
    assert radical(F(4, 3)) * F(".23") * power(F(".97"), -9) < F(".27")
    assert F(".27") ** 2 < 3 * F(".157") ** 2
    sine = F(".245")
    cos = 1 - sine**2 / 2
    shear = F(".254")
    assert sine / cos < shear
    assert 1 / cos < F("1.032") and Z / (1 - F(".1") ** 2 / 2) < F("1.032")
    assert F("1.032") * R < F(".31") / 2
    assert PI_LO / 2 - sine > 2 * F(".64")
    # Straightening with angle normalised to the local opening.
    rad = F(".10")
    ratio = (PI_LO / 2 + rad) / (PI_LO / 2 - rad)
    assert ratio / (1 - rad**2 / 2) ** 2 < F("1.25")
    # A global Gårding estimate uses cyclic cancellation only on the
    # original compatible trace subspace. It needs no regular Robin signs.
    a, b = F(".004"), F(".12")
    log = F("3.402")
    assert sum(log**m / factorial(m) for m in range(22)) > b / a
    I1, I2 = power(a, 16) / F(".64"), power(a, 32) / F("1.28")
    L1, L2 = I1 * (log + 1 / F(".64")), I2 * (log + 1 / F("1.28"))
    cost, width, eta = F(".157"), F(".64"), F(".12")

    def weight(x, y):
        return cost * x / width + cost**2 * y / eta

    ge = F("1.032") * max(2 * weight(L1, L2), eta) * (1 + shear) ** 2
    me = F("1.032") * 4 * weight(I1, I2) / (b * b - a * a)
    ga = F("1.25") * 2 * F(".23") ** 2 * Z * L2
    ma = F("1.25") * 4 * F(".23") ** 2 * Z * I2 / (b * b - a * a)
    # Outside the receiver's planar cap, both edge lengths are >= a.
    Q = cost * power(a, -9)
    young = F(".37")
    alpha = 1 - Z * (ge + ga) - young
    C = (
        me
        + ma
        + F(".23") ** 2 * power(a, -18)
        + 2 * Z * Q / H
        + (Z * RAD * radical(Z) * Q / H) ** 2 / young
    )
    print("Coercivity constants alpha >=", show(alpha, True), "and C <=", show(C))
    assert alpha > F(cert["bridge"]["alpha"]) and C < F(cert["bridge"]["C"])
    assert (alpha - F(cert["bridge"]["eps_grad"])) / (
        1 + F(cert["bridge"]["G_relative"])
    ) > F(cert["bridge"]["alpha_G"])
    assert (C + F(cert["bridge"]["eps_mass"])) / (1 - F(cert["bridge"]["j"])) < F(
        cert["bridge"]["C_G"]
    )


def joint_checks(cert, reversed_24=False):
    """Necessary continuity checks independent of the stored local matrices."""
    vertices = defaultdict(list)

    def overlap(ranges, key):
        low = max(a for a, b in ranges)
        high = min(b for a, b in ranges)
        assert low <= high, ("no common interval", key)
        return low, high

    n = 20
    for (f, i, j), (_, _, _, metrics) in cert["cells"]:
        flip = (i, j) in ((0, 19), (19, 0))
        for k, (L, ell, J0, J1) in enumerate(metrics):
            a, b, c = map(F, L)
            w = F(ell)
            lo, hi = F(J0), F(J1)
            p, h, q = w * a * a, w * a * b, w * (b * b + c * c)
            D = p * q - h * h
            assert p > 0 and 0 < D <= 1 and 0 < lo <= hi
            for x, y in product((0, 1), repeat=2):
                t = 1 - y if flip else y
                if x == t or k == int(x < t):
                    vertices[f, i + x, j + y].append((p, h, q, D, lo, hi))
    assert len(vertices) == 3 * (n + 1) ** 2
    speeds = {}
    pairs = 0
    for key, rows in vertices.items():
        overlap([(lo, hi) for p, h, q, D, lo, hi in rows], key)
        for left, right in combinations(rows, 2):
            # A <= G <= A/det(A) and B <= G force A >= det(A) B.
            p, h, q, D, _, _ = left
            u, v, w = right[:3]
            x, y, z = p - D * u, h - D * v, q - D * w
            assert x >= 0 and z >= 0 and x * z >= y * y, ("tensor order", key)
            pairs += 1
        for dim in (0, 1):
            # g = J adj(G). Parameter velocity along the first or second axis.
            ranges = []
            for p, h, q, D, lo, hi in rows:
                a = (q, p)[dim]
                ranges.append((a * lo, a * hi / D))
            speeds[key, dim] = overlap(ranges, key)
    if not reversed_24:
        print("Shared metric knots", len(vertices), "incident tensor pairs", pairs)
    # The common parameter reversals on b and 2 are already included.
    keys = {
        "a": lambda i: ((0, 0, i), 1),
        "b": lambda i: ((0, n - i, n), 0),
        "2": lambda i: ((1, n - i, n), 0),
        "12": lambda i: ((0, n, i), 1),
        "flat12": lambda i: ((2, i, n), 0),
        "24": lambda i: ((1, n, i), 1),
        "flat24": lambda i: ((2, n, n - i if reversed_24 else i), 1),
    }
    records = {tuple(key): tuple(map(F, row)) for key, row in cert["robin"]}
    for names in (("a", "b", "2"), ("12", "flat12"), ("24", "flat24")):
        for i in range(n + 1):
            velocity = [speeds[keys[name](i)] for name in names]
            signed = {}
            for name in names:
                q = []
                for side in (i - 1, i):
                    if (name, side) in records:
                        a, b, u, v = records[name, side]
                        velocity.append((u * u, v * v))
                        q.append((a, b))
                if q:
                    signed[name] = overlap(q, (name, i))
            overlap(velocity, (names, i))
            if signed:
                assert set(signed) == set(names)
                if len(names) == 3:
                    assert (
                        sum(a for a, b in signed.values())
                        <= 0
                        <= sum(b for a, b in signed.values())
                    )
                else:
                    a, b = signed[names[0]]
                    overlap([(-2 * b, -2 * a), signed[names[1]]], (names, i))
    print("Common edge speeds and signed junction compatibility at 63 knots.")


def side_inputs(cert):
    # Check which full cells have zero projected distance bounds and
    # recover all short endpoint segments from chart incidences.
    cells = {tuple(key): row for key, row in cert["cells"]}
    assert set(cells) == {
        (f, i, j) for f in range(3) for i in range(20) for j in range(20)
    }
    sides = [
        (None, "a", "12", "-b"),
        (None, "8", "24", "-2"),
        (None, None, "flat24", "flat12"),
    ]
    corners = [
        [(0, 0), (0, 19), (19, 19)],
        [(19, 0), (19, 19), (0, 19)],
        [(19, 0), (19, 19)],
    ]
    zero, terminal, regular = set(), set(), set()
    for (f, i, j), (det_min, lo, hi, metrics) in cells.items():
        assert F(det_min) > 0 and len(metrics) == 2
        lows, highs = list(map(F, lo)), list(map(F, hi))
        assert len(lows) == len(highs) == (6 if f == 2 else 5)
        assert all(0 <= x <= y for x, y in zip(lows, highs))
        assert sum(x <= F(".085") for x in lows) <= 1
        if min(lows) == 0:
            tip = lows.index(0)
            assert (i, j) == corners[f][tip]
            assert highs[tip] < F(".00651")
            zero.add((f, i, j))
        for side, index in enumerate(
            (
                i if j == 0 else None,
                j if i == 0 else None,
                j if i == 19 else None,
                i if j == 19 else None,
            )
        ):
            name = sides[f][side]
            if index is None or name in (None, "8"):
                continue
            if name.startswith("-"):
                name, index = name[1:], 19 - index
            group = terminal if min(lows) == 0 else regular
            group.add((name, index))
    assert len(zero) == 8 and len(terminal) == 12 and len(regular) == 128
    assert F("1.032") * F(".00651") < F(".31") / 2
    arcs = {tuple(key): tuple(map(F, row)) for key, row in cert["robin"]}
    assert set(arcs) == regular and regular.isdisjoint(terminal)
    for name in ("12", "24", "a", "b", "2"):
        for index in range(20):
            if (name, index) not in arcs:
                continue
            lo, hi, u, v = arcs[name, index]
            assert lo <= hi and 0 < u <= v
            if name in ("12", "24"):
                a, b, s, t = arcs["flat" + name, index]
                assert (s, t) == (u, v)
                assert max(a, -2 * hi) <= min(b, -2 * lo)
            if name == "a":
                x, y, s, t = arcs["b", index]
                m, n, p, q = arcs["2", index]
                assert (u, v) == (s, t) == (p, q)
                assert lo + x + m <= 0 <= hi + y + n
    print(
        "8 tip cells, 12 terminal and 128 regular side records agree with the incidences."
    )


def ward_sign():
    """The common edge flux is bilinear in two zero-sum triples."""

    def cyclic(v):
        return tuple(v[(i + 1) % 3] - v[i - 1] for i in range(3))

    basis = ((1, -1, 0), (0, 1, -1))
    failures = 0
    for speeds, curves in product(basis, repeat=2):
        beta, robin = cyclic(speeds), cyclic(curves)

        # Multiply by sqrt(3)/sigma. A common tangent contribution drops out.
        def flux(sign, speeds=speeds, curves=curves, beta=beta, robin=robin):
            return {
                -k * b + sign * q * u for k, b, q, u in zip(curves, beta, robin, speeds)
            }

        assert len(flux(1)) == 1
        failures += int(len(flux(-1)) != 1)
    assert failures > 0
    print("Translation edge flux is common. Reversing the global Robin sign fails.")


def challenge(cert):
    # A one-sided sign error at a mirror keeps the energy bulk identical.
    wrong = deepcopy(cert)
    for (name, index), limits in wrong["robin"]:
        if name == "flat24" and index == 1:
            lo, hi = map(F, limits[:2])
            limits[:2] = [str(-hi), str(-lo)]
            break
    else:
        raise AssertionError("Missing test case")
    try:
        side_inputs(wrong)
    except AssertionError:
        print("Reversing the flat 24 receiver sign was rejected.")
    else:
        raise AssertionError("Missed the deliberately reversed mirror sign")
    try:
        joint_checks(cert, reversed_24=True)
    except AssertionError as err:
        assert err.args == (("no common interval", (("24", "flat24"), 0)),)
        print("Reversing the flat 24 parameter failed at its first speed knot.")
    else:
        raise AssertionError("Missed the deliberately reversed mirror parameter")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--sources",
        type=Path,
        help="optional Project Kelvin worktree pinned in README.md",
    )
    args = parser.parse_args()
    cert = read(DATA, DIGEST)
    if args.sources:
        sources(args.sources, cert)
    geometry()
    incidence()
    material(cert)
    caps(cert)
    side_inputs(cert)
    joint_checks(cert)
    ward_sign()
    challenge(cert)
