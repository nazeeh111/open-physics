"""Exclude all other switches of the best paired rank-one reflection.

Use python3 -IB branches.py alongside transition.py.
The contact values and comparisons for the other sectors are separate checks.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial
from pathlib import Path
from runpy import run_path

source = run_path(str(Path(__file__).parent / "transition.py"))
P, diff, split, check = [source[k] for k in ("P", "diff", "split", "check")]
r, h, y = [P({tuple(int(k == j) for k in range(3)): 1}) for j in range(3)]
unit = (0, 1, 1)
half = (0, 1, 2)
quarter = (0, 1, 4)
unbounded = (0, 1, 0)


def det(R, H, Y, M, S, T, K=1):
    """Determinant at (R/K,H/K,Y/M,S/T), scaled by a positive denominator."""
    D, E = 2*K*K+R*R, K+R
    N, C, G = D+H*H, D+H*(2*K-R), D*(2*K+R+H)
    L, J = Y*N+4*M*D, Y*N*N+16*M*D*H*H
    Z, W = D*S-T*E*E, 4*D*N*N*S-T*(G+H*C)**2
    return ((4*L*Z-Y*T*C*C)*(J*W-Y*T*N*N*(G-H*C)**2)
            - 8*Y*T*Z*H*H*E*E*N*N*J)


def controls(Y, M, S, T):
    """Coefficients in nonnegative shift of S, with harmless factors of two."""
    a, b, c = [det(r, h, Y, M, S+i, T) for i in (0, 1, -1)]
    return a, b-c, b+c-2*a


def degrees(*pp):
    return tuple(max(t[j] for p in pp for t in p.v) for j in range(3))


@lru_cache(None)
def transform(n, bounds):
    """Positive common multiplier n! d^n. d=0 denotes the h/(1+h) chart."""
    a, b, d = bounds
    rows = []
    for i in range(n+1):
        f = factorial(i)*factorial(n-i)
        if d == 0:
            rows.append([(i, f)])
            continue
        row = []
        for j in range(n+1):
            u = sum(comb(j, k)*comb(n-j, i-k)*a**(j-k)*b**k
                    for k in range(max(0, j+i-n), min(i, j)+1))
            if u:
                row.append((j, u*f*d**(n-j)))
        rows.append(row)
    return rows


def tensor(p, bounds, deg=None):
    """Nested list in axis order 0,1,2 after three cyclic transforms."""
    n, m, l = deg or degrees(p)
    table = [[[0]*(l+1) for _ in range(m+1)] for _ in range(n+1)]
    for (a, b, c), t in p.v.items():
        table[a][b][c] = t
    for box in bounds:
        rows = transform(len(table)-1, box)
        table = [[[sum(line[k]*w for k, w in row) for row in rows]
                  for line in zip(*plane)] for plane in zip(*table)]
    return table


def flat(table):
    return (u for plane in table for line in plane for u in line)


def positive(p, boxes=(unit, unit, unit)):
    check(min(flat(tensor(p, boxes))) > 0, "strict Bernstein bound")


def hessian(p, boxes, singular=False):
    """Check the matrix itself coefficientwise, with shared degrees and scales."""
    terms = [diff(diff(p, i), j) for i, j in ((0, 0), (1, 1), (0, 1))]
    if singular:
        # Differentiate first. On the small-y tube H = y t.
        terms = [blow(v, 1, 2) for v in terms]
    deg = degrees(*terms)
    tables = [flat(tensor(q, boxes, deg)) for q in terms]
    for i, (a, b, c) in enumerate(zip(*tables, strict=True)):
        if singular and i % (deg[2]+1) == 0:
            check(a >= 0 and b >= 0 and a*b >= c*c, "boundary Hessian")
        else:
            check(a > 0 and a*b > c*c, ("Hessian", i, boxes))
    return (deg[0]+1)*(deg[1]+1)*(deg[2]+1)


def subdivide(table, axis):
    if axis == 2:
        pairs = [[split(line) for line in plane] for plane in table]
        return [[[line[k] for line in plane] for plane in pairs] for k in (0, 1)]
    permuted = ([list(zip(*plane)) for plane in table] if axis == 1
                else [list(zip(*plane)) for plane in zip(*table)])
    u, v = subdivide(permuted, 2)
    if axis == 1:
        return [[list(zip(*plane)) for plane in block] for block in (u, v)]
    return [[list(plane) for plane in zip(*(zip(*t) for t in block))]
            for block in (u, v)]


def cover(p, boxes, skip=lambda b: False, dim=3):
    """Every leaf gives a nonnegative array or meets the supplied exception rule."""
    count = [0, 0, 0]
    def visit(table, cell, depth):
        count[2] = max(count[2], depth)
        if min(flat(table)) >= 0:
            count[0] += 1
            return
        if skip(cell):
            count[1] += 1
            return
        check(depth < 40, ("unfinished", cell))
        axis = depth % dim
        lo, hi = cell[axis]
        mid = (lo+hi)/2
        for part, interval in zip(subdivide(table, axis), [(lo, mid), (mid, hi)]):
            child = cell[:]
            child[axis] = interval
            visit(part, child, depth+1)
    visit(tensor(p, boxes), [(Q(a, d or 1), Q(b, d or 1)) for a, b, d in boxes], 0)
    return count


def blow(p, i, j):
    # Substitute x_i x_j for x_i.
    def power(k):
        k = list(k)
        k[j] += k[i]
        return tuple(k)
    return P({power(k): v for k, v in p.v.items()})


def strip(p, *axes):
    mins = [min(k[i] for k in p.v) if i in axes else 0 for i in range(3)]
    return P({tuple(a-b for a, b in zip(k, mins)): v for k, v in p.v.items()})


def reverse(p, i):
    n = degrees(p)[i]
    def invert(k):
        k = list(k)
        k[i] = n-k[i]
        return tuple(k)
    return P({invert(k): v for k, v in p.v.items()})


def small():
    """Cover the singular range 0 < y <= 1/2."""
    S, T = 1728+72*y-6*y*y+y**3, 1152
    # Strictly higher than reuse, after cancelling a power of y.
    positive(strip(4*(y+4)*S-(7*y+24)*T, 2), (unit, unit, half))
    # Trial R=1, h=y/8 beats this value.
    positive(strip(-det(P.of(8), y, y, 1, S, T, 8), 2), (unit, unit, half))
    tube = ((95, 105, 100), quarter, half)
    size = sum(hessian(q, tube, True) for q in controls(y, 1, S, T))
    # Remaining coordinates delta = 2-R, h, y.
    p = det(2-r, h, y, 1, S, T)
    counts = []
    def test(q, a, b, c, skip=lambda t: False):
        counts.append(cover(q, (a, b, c), skip))
    # h <= 1. At small delta, compare y to delta for a radial subdivision.
    test(strip(blow(p, 2, 0), 0), half, unit, unit)
    test(strip(blow(p, 0, 2), 2), unit, unit, half)
    for d in ((1, 2, 2), (1, 3, 1)):
        test(p, d, (1, 8, 8), half)
        test(strip(blow(p, 2, 1), 1), d, (0, 1, 8), (0, 4, 1))
    for d in ((10, 19, 20), (21, 60, 20)):
        test(strip(blow(p, 1, 2), 2), d, quarter, half)
    # h >= 1. Use v=1/h. First handle y >= 16 delta v.
    p = reverse(p, 1)
    d, a = (0, 3, 1), (0, 1, 16)
    test(strip(blow(p, 0, 2), 2), a, unit, half)
    test(strip(blow(blow(p, 2, 0), 1, 2), 0, 2), d, a, (0, 16, 1),
         lambda x: 2*x[0][0]*x[2][0] > 1)
    # y = delta v k, 0 <= k <= 16.
    p = strip(blow(blow(p, 2, 0), 2, 1), 0, 1)
    for i, j in ((0, 4), (8, 12), (12, 16)):
        test(p, d, unit, (i, j, 1), lambda x: 2*x[0][0]*x[1][0]*x[2][0] > 1)
    # k in [4,8]. Write x=8-k and split at x=4v to resolve x=v=0.
    p = sum((P({(i, j, 0): w})*(8-y)**k for (i, j, k), w in p.v.items()), P.of(0))
    for d in ((0, 3, 2), (3, 6, 2)):
        test(strip(blow(p, 2, 1), 1), d, unit, (0, 4, 1),
             lambda a: 2*a[0][0]*a[1][0]*(8-a[1][1]*a[2][1]) > 1)
        test(strip(blow(p, 1, 2), 2), d, quarter, (0, 4, 1),
             lambda a: 2*a[0][0]*a[1][0]*a[2][0]*(8-a[2][1]) > 1)
    print("small", len(counts), totals(counts), "Hessian controls", size)


def totals(counts):
    i, j, k = zip(*counts)
    return sum(i), sum(j), max(k)


# a,b,M specify y in [a/M,b/M]. The next three entries are the values of
# 10^12 L at the left, middle and right, interpolated quadratically.
# The next four are 10^6 R,10^6 h at the two ends, interpolated linearly.
# The last two are spatial margins scaled by 10^6, except on the crossing slab.
data = [
    (500000, 533333, 1000000, 1530056055772, 1531020715768, 1531983226103, 1000014, 62769, 1000020, 66995, 20000, 20000),
    (533333, 566667, 1000000, 1531983226103, 1532943638573, 1533901947193, 1000020, 66995, 1000029, 71230, 20000, 20000),
    (566667, 600000, 1000000, 1533901947193, 1534858146132, 1535812286898, 1000029, 71230, 1000040, 75474, 20000, 20000),
    (60, 65, 100, 1535812286898, 1537239702687, 1538662614318, 1000040, 75474, 1000061, 81859, 20000, 20000),
    (65, 70, 100, 1538662614318, 1540081097216, 1541495226287, 1000061, 81859, 1000089, 88269, 20000, 20000),
    (70, 75, 100, 1541495226287, 1542905075910, 1544310719944, 1000089, 88269, 1000123, 94706, 20000, 20000),
    (75, 85, 100, 1544310719944, 1547109684033, 1549892698900, 1000123, 94706, 1000216, 107674, 20000, 20000),
    (85, 95, 100, 1549892698900, 1552660336581, 1555413160970, 1000216, 107674, 1000349, 120786, 20000, 20000),
    (95, 115, 100, 1555413160970, 1560876586308, 1566287334531, 1000349, 120786, 1000760, 147550, 20000, 20000),
    (115, 135, 100, 1566287334531, 1571649658627, 1576967723765, 1000760, 147550, 1001416, 175251, 20000, 20000),
    (135, 150, 100, 1576967723765, 1580929696584, 1584870798014, 1001416, 175251, 1002102, 196837, 20000, 20000),
    (150, 155, 100, 1584870798014, 1586180156624, 1587487450264, 1002102, 196837, 1002372, 204222, 20000, 20000),
    (15500, 15569, 10000, 1587488440264, 1587668688207, 1587848898208, 1002372, 204222, 1002411, 205249, 20000, 20000),
    (15569, 15571, 10000, 1587848907208, 1587854130122, 1587859353004, 1002411, 205249, 1002413, 205279, 20000, 20000),
    (15571, 15600, 10000, 1587859400823, 1587936008854, 1588012612587, 1583301, 1879113, 1582586, 1877946, 8000, 25000),
    (156, 160, 100, 1588012222587, 1589068394879, 1590123789061, 1582586, 1877946, 1572719, 1861804, 8000, 25000),
    (160, 164, 100, 1590123789061, 1591178442209, 1592232391695, 1572719, 1861804, 1562831, 1845568, 8000, 25000),
    (164, 168, 100, 1592232391695, 1593285675216, 1594338330835, 1562831, 1845568, 1552915, 1829231, 8000, 25000),
    (168, 172, 100, 1594338330835, 1595390397016, 1596441912674, 1552915, 1829231, 1542963, 1812784, 8000, 25000),
    (172, 176, 100, 1596441912674, 1597492917210, 1598543450563, 1542963, 1812784, 1532966, 1796218, 8000, 25000),
    (176, 180, 100, 1598543450563, 1599593553259, 1600643266467, 1532966, 1796218, 1522914, 1779521, 8000, 25000),
    (180, 185, 100, 1600643266467, 1601954924111, 1603266122112, 1522914, 1779521, 1510255, 1758448, 9000, 25000),
    (185, 190, 100, 1603266122112, 1604576945996, 1605887483582, 1510255, 1758448, 1497468, 1737122, 9000, 25000),
    (190, 195, 100, 1605887483582, 1607197825236, 1608508064146, 1497468, 1737122, 1484528, 1715510, 9000, 25000),
    (195, 200, 100, 1608508064146, 1609818296643, 1611128622548, 1484528, 1715510, 1471402, 1693570, 9000, 25000),
    (200, 205, 100, 1611128622548, 1612439145571, 1613749973763, 1471402, 1693570, 1458053, 1671252, 9000, 25000),
    (205, 210, 100, 1613749973763, 1615061220028, 1616373002711, 1458053, 1671252, 1444438, 1648496, 9000, 25000),
    (210, 215, 100, 1616373002711, 1617685446282, 1618998682123, 1444438, 1648496, 1430502, 1625225, 9000, 25000),
    (215, 220, 100, 1618998682123, 1620312849450, 1621628096403, 1430502, 1625225, 1416179, 1601344, 9000, 25000),
    (220, 225, 100, 1621628096403, 1622944581338, 1624262474379, 1416179, 1601344, 1401385, 1576730, 9000, 25000),
    (225, 230, 100, 1624262474379, 1625581959291, 1626903235784, 1401385, 1576730, 1386010, 1551221, 9000, 25000),
    (230, 235, 100, 1626903235784, 1628226522362, 1629552059908, 1386010, 1551221, 1369906, 1524596, 9000, 25000),
    (235, 240, 100, 1629552059908, 1630880116266, 1632210992203, 1369906, 1524596, 1352863, 1496540, 9000, 25000),
    (240, 244, 100, 1632210992203, 1633277950986, 1634347130021, 1352863, 1496540, 1338346, 1472754, 9000, 25000),
    (244, 248, 100, 1634347130021, 1635418753177, 1636493076470, 1338346, 1472754, 1322786, 1447382, 9000, 25000),
    (248, 252, 100, 1636493076470, 1637570396810, 1638651064424, 1322786, 1447382, 1305797, 1419838, 9000, 25000),
    (252, 256, 100, 1638651064424, 1639735501214, 1640824229284, 1305797, 1419838, 1286694, 1389082, 9000, 25000),
    (256, 258, 100, 1640824229284, 1641370404104, 1641917918225, 1286694, 1389082, 1275958, 1371904, 9000, 22000),
    (258, 260, 100, 1641917918225, 1642466892264, 1643017470827, 1275958, 1371904, 1264030, 1352913, 9000, 22000),
    (2600000, 2619549, 1000000, 1643017470827, 1643557354706, 1644099151081, 1264030, 1352913, 1250622, 1331692, 9000, 22000),
]
crossing = [
    ((10021, 10027, 10000), (2050, 2055, 10000)),
    ((1581, 1586, 1000), (1872, 1886, 1000)),
]
cycle = ((98, 102, 100), (97, 103, 100))
cross_y = (15569, 15571, 10000)
cycle_y = (2600000, 2619549, 1000000)


def slopetest():
    """Compare -P_y/P_F to 21/400 on both boxes of the crossing slab."""
    low, high, T = 1587848, 1587861, 10**6
    values = []
    for i in (2*low, low+high, 2*high):
        p, q, _ = controls(y, 1, i, 2*T)
        values.append(400*diff(p, 2)+21*T*q)
    u, v, w = values
    for sign, tube in zip([1, -1], crossing):
        box = (*tube, cross_y)
        positive(det(r, h, y, 1, high, T), box)
        for z in (u, 4*v-u-w, w):
            positive(sign*z, box)
    print("strict slope split at 21/400 on both crossing boxes")


def cycletest():
    p = det(r, h, y, 1, 2*(y+2), y+3)
    check(all(i+j >= 2 for i, j, _ in det(1+r, 1+h, y, 1, 2*(y+2), y+3).v),
          "stationary cycle identity")
    hessian(p, (*cycle, cycle_y))
    print("strict cycle comparison on the last auxiliary box")


def regular():
    start, counts, size = Q(1, 2), [], 0
    T, K = 10**12, 10**6
    for a, b, M, f, g, u, i, j, k, l, dx, dz in data:
        check(start == Q(a, M) < Q(b, M), "slab continuity")
        start = Q(b, M)
        # Here the polynomial variable y is a parameter on [0,1].
        Y = a+(b-a)*y
        S = f+(4*g-3*f-u)*y+2*(f+u-2*g)*y*y
        positive(4*(Y+4*M)*S-(7*Y+24*M)*T)
        R, H = i+(k-i)*y, j+(l-j)*y
        check(-K <= min(i, k) and max(i, k) <= 2*K and min(j, l) >= 0, "witness")
        positive(-det(R, H, Y, M, S, T, K))
        boxes = [((min(i, k)-dx, max(i, k)+dx, K),
                  (min(j, l)-dz, max(j, l)+dz, K))]
        if (a, b, M) == cross_y:
            boxes = crossing
            positive(S-1587848*(T//10**6))
        if (a, b, M) == cycle_y:
            boxes.append(cycle)
        pp = controls(Y, M, S, T)
        for tube in boxes:
            (x0, x1, m), (h0, h1, n) = tube
            check(-m < x0 < x1 < 2*m and 0 < h0 < h1, "tube in interior")
            size += sum(hessian(p, (*tube, unit)) for p in pp)
        def skip(cell):
            (R0, R1), (z0, z1), _ = cell
            return any(x0 <= m*R0 and m*R1 <= x1 and
                       h0*(1-z0) <= n*z0 and n*z1 <= h1*(1-z1)
                       for (x0, x1, m), (h0, h1, n) in boxes)
        counts.append(cover(pp[0], ((-1, 2, 1), unbounded, unit), skip, dim=2))
    check(start == Q(2619549, 10**6), "final endpoint")
    print("regular", len(counts), totals(counts), "Hessian controls", size)


if __name__ == "__main__":
    slopetest()
    cycletest()
    small()
    regular()
