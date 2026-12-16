"""Exact arithmetic tests for the transverse projections and rare-line model.

Run with python3 -B rotation_reflection_audit.py. No external packages.
"""
from fractions import Fraction as F
from itertools import product


def minimum_gap(points):
    q = sorted(points)
    return min(y - x for x, y in zip(q, q[1:]))


def check_projection():
    tested = 0
    for i in range(4001):
        s = F(i, 6000)
        if s <= F(1, 4):
            # Transverse reflection along the spatial displacement.
            g = (1 - s) / 2
            target = 2 - g
            q = (1 + s) / 2
            # Largest possible b for this case uses r=13/20.
            b_sq = q*q / (F(13, 20)**2 - s*s)
            assert b_sq <= F(25, 24)**2
            assert target > 2*q
            def offsets(sign):
                return [0, q + sign*s, target - q + sign*s, target]
        else:
            # Reflection perpendicular to the spatial displacement.
            # The comparison is in the limit of vanishing tilt.
            target = (1 - s / 2) if s <= F(1, 2) else s / 2
            b_sq = F(0)
            def offsets(sign):
                return [0, sign*s, target, target + sign*s]
        for first, last in product((-1, 1), repeat=2):
            positions = offsets(first) + [2 + x for x in offsets(last)]
            gap = minimum_gap(positions)
            assert 16 * gap**2 >= 1 + b_sq
            tested += 1
    # A single transverse offset 1/4 fails at the crossing.
    assert minimum_gap([0, F(1,4), F(1,4), F(1,2)]) == 0
    print(f"Transverse geometry passed for {tested} adjacent pairs")


def price(t, p):
    # d-step probability of returning to occupied, given occupied.
    return p + (1 - p) * F(1, 2)**t


def line(times, p):
    # Exact moment along one line by the factor formula.
    if not times:
        return F(1)
    if len(times) % 2:
        return F(0)
    a = p
    for i, (u, v) in enumerate(zip(times, times[1:])):
        assert v - u >= 4
        a *= price(v - u, p)
        if i % 2 == 0:
            a *= -F(1, 2)**(v - u - 2)*F(3, 4)**2
    return a


def direct(times, p):
    # Independent finite-state recurrence on (Y,S), carrying the
    # previously measured sign and occupancy within each stencil.
    if not times:
        return F(1)
    start = times[0] - 1
    f = {(u, v, 0): (p if u else 1-p)/2 for u in (0, 1) for v in (-1,1)}
    for t in range(start, times[-1] + 2):
        g = {}
        for (u, v, k), w in f.items():
            if t + 1 in times:
                k = v
            if t in times:
                w *= u
            if t - 1 in times:
                w *= v - k
                k = 0
            for a in (0, 1):
                for b in (-1, 1):
                    prob = F(int(u == a) + (p if a == 1 else 1-p), 2)
                    prob *= F(1 + 2*int(b == v), 4)
                    g[(a,b,k)] = g.get((a,b,k), F(0)) + prob*w
        f = g
    return sum(f.values())


def check_rows():
    tested = 0
    for p in (F(1, 3), F(1, 100), F(1, 10**8)):
        for n in range(1, 5):
            val = F(0)
            slots = tuple(range(0, 8*n, 4))
            for choice in product((0,1), repeat=2*n):
                left = tuple(t for t,z in zip(slots, choice) if not z)
                right = tuple(t for t,z in zip(slots, choice) if z)
                a = line(left, p)
                b = line(right, p)
                assert a == direct(left, p)
                signed = a*b*(-1)**len(right)
                assert (-1)**n * signed >= 0
                val += signed
                tested += 1
            z = val**2
            assert z >= (p*price(4, p)**(2*n-1)*F(9, 64)**n)**2
            assert z <= (2**(2*n)*p)**2
            if n > 1:
                assert z**(n-1) >= prev**n
            prev = z
    assert price(4, F(0))*F(3, 8) == F(3, 128)
    print(f"Line products and two-row signs passed for {tested} assignments")


if __name__ == "__main__":
    check_projection()
    check_rows()
