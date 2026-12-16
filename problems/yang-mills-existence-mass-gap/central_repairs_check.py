"""Exact finite tests for Central defects and conditional localization.

Run with python3 -B central_repairs_check.py. No dependency outside the standard library.
"""
from itertools import product
from random import Random


def step(x, axis, n=1):
    return x[:axis] + (x[axis] + n,) + x[axis + 1:]


def push(d, key, value, mod):
    a = (d.get(key, 0) + value) % mod
    if a:
        d[key] = a
    elif key in d:
        del d[key]


def boundary(faces, mod):
    edges = {}
    for (x, i, j), v in faces.items():
        push(edges, (x, i), v, mod)
        push(edges, (step(x, i), j), v, mod)
        push(edges, (step(x, j), i), -v, mod)
        push(edges, (x, j), -v, mod)
    return edges


def divergence(edges, mod):
    vertices = {}
    for (x, i), v in edges.items():
        push(vertices, x, -v, mod)
        push(vertices, step(x, i), v, mod)
    return vertices


def fill(edges, root, mod):
    assert not divergence(edges, mod)
    h = {}
    for axis in range(4):
        projected = {}
        for (x, i), v in edges.items():
            if i == axis:
                continue
            new = step(x, axis, root[axis] - x[axis])
            push(projected, (new, i), v, mod)
            for at in range(min(x[axis], root[axis]), max(x[axis], root[axis])):
                y = step(x, axis, at - x[axis])
                sign = (1 if x[axis] < root[axis] else -1) * (1 if i < axis else -1)
                push(h, (y, min(i, axis), max(i, axis)), sign*v, mod)
        edges = projected
        assert not divergence(edges, mod)
    assert not edges
    return h


def check_chains():
    rng = Random(20261214)
    for mod in (2, 3, 4, 5, 6):
        for _ in range(80):
            h = {}
            for _ in range(23):
                x = tuple(rng.randrange(-3, 4) for _ in range(4))
                i, j = sorted(rng.sample(range(4), 2))
                push(h, (x, i, j), rng.randrange(1, mod), mod)
            z = boundary(h, mod)
            assert not divergence(z, mod)
            hh = fill(z, (1, -2, 0, 3), mod)
            assert boundary(hh, mod) == z
            assert len(hh) <= (4 * 7) * len(z)
    for d in (3, 7, 17, 31):
        h = {((i, 0, 0, j), 0, 3): 1 for i in range(d) for j in range(d)}
        z = boundary(h, 3)
        assert len(z) == 4*d
        assert fill(z, (0, 0, 0, 0), 3) == h
    print("400 central-cycle fills over five coefficient groups and four quadratic squares passed")


def so3_field(m, side):
    # SO(3) rotations about a fixed axis in integral units of 2π/m².
    # Short logarithms give the parity of lifted plaquettes exactly.
    # Use a finite square in the other two coordinates.
    links = {}
    for x, t in product(range(1, side+1), repeat=2):
        for y, z in product(range(m), repeat=2):
            u = (x, y, z, t)
            if y == 0 and z > 0:
                links[u, 1] = m*(m-z)
            if y > 0:
                links[u, 2] = y-m
    def a(x, axis):
        return links.get((x, axis), 0)
    candidates = set()
    for (x, axis) in links:
        for other in range(4):
            if other != axis:
                for y in (x, step(x, other, -1)):
                    candidates.add((y, min(axis, other), max(axis, other)))
    defect = {}
    for x, i, j in candidates:
        curl = a(x, i) + a(step(x, i), j) - a(step(x, j), i) - a(x, j)
        if (i, j) == (1, 2) and all(0 <= x[d] < m for d in (1, 2)):
            assert curl == 1 - m*m*int(x[1] == x[2] == 0)
        central = (curl + m*m//2) // (m*m)
        assert abs(curl-central*m*m) < m*m/2
        if central % 2:
            # Dual of plaquette with initial vertex x. Dual vertices
            # identify four-boxes by their lower integer corners.
            d, e = [k for k in range(4) if k not in (i, j)]
            defect[step(step(x, d, -1), e, -1), d, e] = 1
    loop = boundary(defect, 2)
    assert loop and not divergence(loop, 2)
    assert sum(v for (x, i, j), v in defect.items()
               if (i, j) == (0, 3) and x[0] == x[3] == side//2) % 2 == 1
    h = fill(loop, (0, 0, 0, 0), 2)
    assert boundary(h, 2) == loop
    for key in h:
        push(defect, key, 1, 2)
    assert not boundary(defect, 2)
    return len(loop), len(h)


def check_so3():
    data = {(m, s): so3_field(m, s) for m, s in ((5, 6), (7, 8), (11, 12))}
    print(f"SO(3) slab checked (dual loop length, sweep area) {data}")


def check_slice_count():
    # Compute the transverse defects from the prescribed lifted links.
    # Check both interior and exterior transitions, including wraparound.
    for q in (3, 4, 5):
        m = 2*q + 1
        n = 5
        period = 12*q
        def defect(inside):
            def angle(y, z, axis):
                y, z = y % period, z % period
                if inside and y < m and z < m:
                    if axis == 1 and y == 0 and z > 0:
                        return m*(m-z)
                    if axis == 2 and y > 0:
                        return y-m
                return 0
            total = 0
            for y, z in product(range(period), repeat=2):
                curl = (angle(y,z,1)+angle(y+1,z,2)
                        -angle(y,z+1,1)-angle(y,z,2))
                central = (curl + m*m//2) // (m*m)
                assert curl-m*m*central == int(inside and y<m and z<m)
                total += central
            return total % 2
        parity = defect(False), defect(True)
        assert parity == (0, 1)
        slices = list(product(range(1, period, q), repeat=2))
        charges = [parity[int(x <= n*q and t <= n*q)] for x,t in slices]
        assert min(charges.count(0), charges.count(1)) == n*n
        assert len({(x//q, t//q) for x,t in slices}) == len(slices)
    print("Periodic transverse slice charges passed at 3 box widths")


def check_covered_walks():
    # Deterministic part of the dyadic lemma. For an arbitrary list of
    # component sizes, use the smallest walk budget compatible with the
    # nonexceptional dyadic inequalities (take e^{-h/32}=1/64).
    rng = Random(521)
    for _ in range(1500):
        sizes = [rng.randint(1, 64) for _ in range(rng.randrange(32))]
        threshold = rng.randrange(65)
        shells = (1, 2, 4, 8, 16, 32, 64)
        counts = {s: sum(s <= a < 2*s for a in sizes) for s in shells}
        budget = max([0] + [count*64**s for s,count in counts.items()
                            if s*count >= threshold])
        # sum_{s>=1} s^2 / 64^s = 64*65/63^3 < 2/64.
        assert 64*sum(a*a for a in sizes) <= 8*64*threshold**2 + 8*budget
    print("1500 dyadic walk majorants passed")


if __name__ == "__main__":
    check_chains()
    check_so3()
    check_slice_count()
    check_covered_walks()
