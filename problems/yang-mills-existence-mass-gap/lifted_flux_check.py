"""Exact finite tests of lifted-flux.tex. No third-party dependencies.

Cells below belong to the dual complex. The repair fixtures are finite
geometry checks, independent of the probability estimate. All Fourier
arithmetic is in Gaussian integers small enough for exact binary doubles.
"""

L = 12
axes = range(4)
planes = [(i, j) for i in axes for j in axes if i < j]


def step(x, i, dx=1, periodic=True):
    value = x[i]+dx
    if periodic:
        value %= L
    return x[:i]+(value,)+x[i+1:]


def boundary(cells, periodic=True):
    out = set()
    for x, dims in cells:
        for i in dims:
            d = tuple(j for j in dims if j != i)
            out ^= {(x, d), (step(x, i, 1, periodic), d)}
    return out


def periods(cells):
    assert not boundary(cells)
    vector = []
    for plane in planes:
        i, j = plane
        found = set()
        for x, dims in cells:
            if dims == plane:
                found ^= {(x[i], x[j])}
        assert len(found) in (0, L**2)
        vector.append(int(bool(found)))
    return tuple(vector)


def path(start, end, order=(1, 2, 3)):
    x, out = start, set()
    for i in order:
        delta = (end[i]-x[i]) % L
        if delta > L//2:
            delta -= L
        for _ in range(abs(delta)):
            y = step(x, i, 1 if delta > 0 else -1)
            out ^= {(x if delta > 0 else y, (i,))}
            x = y
    assert x == end
    return out


def shortest(points, order):
    # An optimal pairing of endpoints realizes a shortest binary chain.
    # Tiny fixtures permit direct enumeration of all pairings.
    if not points:
        return set()
    choices = []
    for j in range(1, len(points)):
        current = path(points[0], points[j], order)
        future = shortest(points[1:j]+points[j+1:], order)
        choices.append(current ^ future)
    return min(choices, key=len)


def lift_graph(edges):
    adj = {}
    for x, (i,) in edges:
        y = step(x, i)
        adj.setdefault(x, []).append((y, i, 1))
        adj.setdefault(y, []).append((x, i, -1))
    lifted = {}
    for root in adj:
        if root in lifted:
            continue
        lifted[root] = root
        todo = [root]
        while todo:
            x = todo.pop()
            for y, i, dx in adj[x]:
                value = step(lifted[x], i, dx, False)
                if y in lifted:
                    if lifted[y] != value:
                        raise ValueError("nonzero winding")
                else:
                    lifted[y] = value
                    todo.append(y)
    return {(lifted[x], d) for x, d in edges}


def fill(edges, order):
    # Contract a lifted cycle by successively flattening coordinates.
    assert not boundary(edges)
    cycle = lift_graph(edges)
    assert not boundary(cycle, False)
    faces = set()
    for axis in order:
        if not cycle:
            break
        new = set()
        floor = min(x[axis] for x, _ in cycle)
        for x, (j,) in cycle:
            if j == axis:
                continue
            y = x
            while y[axis] > floor:
                y = step(y, axis, -1, False)
                faces ^= {(y, tuple(sorted((axis, j))))}
            new ^= {(y, (j,))}
        cycle = new
    assert not cycle
    out = set()
    for x, d in faces:
        out ^= {(tuple(j % L for j in x), d)}
    assert boundary(out) == edges
    return out


def seam_fill(errors, seams, order):
    defects = boundary(errors)
    interior = set(defects)
    vertical = set()
    for s in seams:
        prev = (s-1) % L
        crossing = {edge for edge in defects if edge[1] == (0,) and edge[0][0] == prev}
        ends = sorted(x for x, _ in crossing)
        correction = shortest(ends, [j for j in order if j != 0])
        assert boundary(correction) == {(x, ()) for x in ends}
        strips = {(x, (0, j)) for x, (j,) in correction}
        vertical ^= strips
        interior ^= boundary(strips)
        assert not any(x[0] == prev and d == (0,) for x, d in interior)
    glued = set(vertical)
    for i, begin in enumerate(seams):
        end = seams[(i+1) % len(seams)]
        width = (end-begin) % L
        slab = {(x, d) for x, d in interior if (x[0]-begin) % L < width}
        assert not boundary(slab)
        inside = fill(slab, order)
        assert all((x[0]-begin) % L < width-int(0 in d) for x, d in inside)
        glued ^= inside
    assert boundary(glued) == defects
    return glued


def check_seams():
    count = 0
    # The first error is a detour of four edges across the spatial seam.
    # Its endpoints admit a strictly shorter two-edge recovery.
    x, y, z, w = (11, 11, 2, 2), (11, 11, 3, 2), (11, 1, 3, 2), (11, 1, 2, 2)
    route = path(x, y) ^ path(y, z) ^ path(z, w)
    detour = {(a, (0, i)) for a, (i,) in route}
    assert len(detour) == 4
    assert len(shortest([x, w], (1, 2, 3))) == 2
    # A closed sheet gives a known nonzero flux in each of the six planes.
    sheets = []
    for i, j in planes:
        sheet = {(step(step((0, 0, 0, 0), i, u), j, v), (i, j))
                 for u in range(L) for v in range(L)}
        sheets.append(sheet)
    reference = set().union(*sheets)
    assert periods(reference) == (1,)*6
    for shift in range(L):
        errors = detour | {((2, 4, 8, 3), (0, 2)), ((5, 6, 9, 7), (0, 3)),
                           ((8, 3, 7, 5), (0, 3)), ((8, 1, 7, 7), (0, 2)),
                           ((8, 1, 8, 7), (0, 3)), ((0, 5, 6, 3), (1, 2))}
        errors = {(step(a, 0, shift), d) for a, d in errors}
        for seams in ((0, 6), (0, 5), (0, 7), (0, 3, 6, 9)):
            for order in ((0, 1, 2, 3), (3, 2, 1, 0), (2, 0, 3, 1)):
                correction = seam_fill(errors, seams, order)
                assert periods(reference ^ errors ^ correction) == (1,)*6
                if shift == 0:
                    assert correction != errors
                count += 1
    winding = {((3, j, 5, 2), (1,)) for j in range(L)}
    try:
        lift_graph(winding)
    except ValueError:
        pass
    else:
        raise AssertionError("a winding component was accepted")
    return count


def vectors(q):
    return [(a, b, c) for a in range(q) for b in range(q) for c in range(q)]


def phase(a, b):
    return (1, 1j, -1, -1j)[sum(x*y for x, y in zip(a, b)) % 4]


def check_fourier():
    V2, V4 = vectors(2), vectors(4)
    count = 0
    # Equation for the closing seam in the lifted kernel. Both v and
    # the sign correction l vary. The temporal holonomy is v+2*tau.
    for e in V4:
        for g in V4:
            v = tuple(x % 2 for x in g)
            correction = tuple(x//2 for x in g)
            for tau in V2:
                factor = (-1)**sum(a*(b+c) for a, b, c in zip(e, correction, tau))
                expected = tuple(a+2*b for a, b in zip(v, tau))
                assert phase(e, g)*factor == phase(e, expected)
                count += 1
    # Check swapping axes 0,1 on a tensor with no incidental evenness.
    def swap(M, T):
        return (M[0], T[2], T[1]), (-T[0] % 4, M[2], M[1])

    def seed(M, T):
        return (sum(3**i*x for i, x in enumerate(M+T))**2 + 17*M[2]*T[0]) % 113

    C = {(M, T): seed(M, T)+seed(*swap(M, T)) for M in V4 for T in V4}
    P = {(e, T): phase(e, T) for e in V4 for T in V4}
    d = {(M, e): sum(P[e, T]*C[M, T] for T in V4) for M in V4 for e in V4}
    assert any(x.imag != 0 for x in d.values())
    for M in V4:
        for a in V2:
            lhs = sum(d[M, tuple(i+2*j for i, j in zip(a, k))] for k in V2)
            rhs = sum(P[a, tuple(2*j for j in k)]*C[M, tuple(2*j for j in k)] for k in V2)
            assert lhs == 8*rhs
    phases = (1, 1j, -1, -1j)
    for M in V4:
        for e in V4:
            actual = 0
            for u in V4:
                if u[0] != M[0]:
                    continue
                for w in V4:
                    if w[0] != -e[0] % 4:
                        continue
                    i = e[1]*u[2]+e[2]*u[1]-w[1]*M[2]-w[2]*M[1]
                    actual += phases[i % 4]*d[u, w]
            assert actual == 16*d[M, e]
    return count, len(d)


if __name__ == "__main__":
    print("Seam fillings and winding rejection", check_seams())
    print("Lift phases and rotated Fourier entries", check_fourier())
