"""Exact finite checks for magnetic-purity.tex. Python 3 with no dependencies.

The torus fixtures exercise cohomology, cut placement, seam crossings, and
the signs of the actual SU(4)/{+I,-I} example. They are not Gibbs samples.
"""

# Monomial SU(4) matrices. (k, a) in column j denotes xi**a * e_k,
# xi = exp(pi*i/4). All exponents are integers modulo eight.
I = tuple((j, 0) for j in range(4))
P = tuple(((j+1) % 4, 1) for j in range(4))
Q = tuple((j, (1+2*j) % 8) for j in range(4))


def multiply(*args):
    out = I
    for right in args:
        out = tuple((out[k][0], (a+out[k][1]) % 8) for k, a in right)
    return out


def inverse(M):
    result = [None]*4
    for j, (k, a) in enumerate(M):
        result[k] = (j, -a % 8)
    return tuple(result)


def scalar(a):
    return tuple((j, a % 8) for j in range(4))


def determinant(M):
    inversions = sum(M[i][0] > M[j][0] for j in range(4) for i in range(j))
    return (sum(a for _, a in M) + 4*inversions) % 8


# Cubical cochains over F_2 are sets of (base vertex, sorted coordinate axes).
N = 12
axes = range(4)
pairs = [(i, j) for i in axes for j in axes if i < j]


def step(x, i, dx):
    return x[:i]+((x[i]+dx) % N,)+x[i+1:]


def coboundary(cells):
    result = set()
    for x, directions in cells:
        for i in axes:
            if i not in directions:
                face = tuple(sorted(directions+(i,)))
                result ^= {(x, face), (step(x, i, -1), face)}
    return result


def dual_vertices(cell):
    x, directions = cell
    corners = {x}
    for i in axes:
        if i not in directions:
            corners |= {step(y, i, -1) for y in corners}
    return corners


def reflect(cell, i):
    x, directions = cell
    y = x[:i]+((1-x[i]-(i in directions)) % N,)+x[i+1:]
    return y, directions


def sheet(ij):
    k, l = [a for a in axes if a not in ij]
    return {(step(step((0, 0, 0, 0), k, u), l, v), ij)
            for u in range(N) for v in range(N)}


def flux(c):
    assert not coboundary(c)
    result = []
    for ij in pairs:
        k, l = [a for a in axes if a not in ij]
        planes = set()
        for x, face in c:
            if face == ij:
                planes ^= {(x[k], x[l])}
        assert len(planes) in (0, N*N)
        result.append(int(bool(planes)))
    return tuple(result)


def solve(target, faces):
    # Row-reduce the dual boundaries, with the accumulated filling on the side.
    basis = {}
    for face in faces:
        col, filling = coboundary({face}), {face}
        while col:
            pivot = min(col)
            if pivot not in basis:
                basis[pivot] = col, filling
                break
            v, chain = basis[pivot]
            col ^= v
            filling ^= chain
    residue, answer = set(target), set()
    while residue:
        v, chain = basis[min(residue)]
        residue ^= v
        answer ^= chain
    assert coboundary(answer) == target
    return answer


def decode(c, bad, reverse):
    vertices = set().union(*(dual_vertices(p) for p in bad))
    components = []
    while vertices:
        component = {vertices.pop()}
        todo = list(component)
        while todo:
            x = todo.pop()
            neighbors = {y for y in vertices
                         if all((x[i]-y[i]) % N in (0, 1, N-1) for i in axes)}
            component |= neighbors
            vertices -= neighbors
            todo.extend(neighbors)
        components.append(component)
    defects = coboundary(c)
    assert defects and not coboundary(defects)
    out = set(c)
    for component in components:
        local = {d for d in defects if dual_vertices(d) <= component}
        defects -= local
        assert not coboundary(local)
        # These fixtures consist of isolated link stars. Each rectangular
        # hull is filled out completely by the component, even across a seam.
        sizes = [len({x[i] for x in component}) for i in axes]
        assert sorted(sizes) == [1, 2, 2, 2] and len(component) == 8
        possible = sorted(((x, ij) for x in component for ij in pairs
                           if dual_vertices((x, ij)) <= component), reverse=reverse)
        assert len(possible) == 6
        out ^= solve(local, possible)
    assert not defects
    return flux(out)


def check_fluxes():
    assert determinant(P) == determinant(Q) == 0
    assert multiply(P, Q, inverse(P), inverse(Q)) == scalar(-2)
    targets = [1, 3]
    stacks = {j: sheet((0, j)) for j in targets}
    for s in stacks.values():
        assert not coboundary(s)
    stars = {((0, 0, 0, 0), (0,)), ((6, 5, 6, 7), (2,))}
    changes = {(((3*j) % N, (j+5) % N, (j*j) % N, (j+2) % N), (j % 4,))
               for j in range(18)}
    checks = 0
    for mask in range(4):
        holonomies = [P, Q, I, Q]
        c = set()
        for bit, i in enumerate(targets):
            if mask >> bit & 1:
                holonomies[i] = inverse(Q)
                c ^= stacks[i]
        for i, j in pairs:
            a, b = holonomies[i], holonomies[j]
            face = multiply(a, b, inverse(a), inverse(b))
            corrected = multiply(scalar(2 if i == 0 and j in targets else 0), face)
            assert corrected == scalar(4 if ((0, 0, 0, 0), (i, j)) in c else 0)
        expected = flux(c)
        for r in range(4):
            reflected = set(c)
            bad_links = set(stars)
            for bit, i in enumerate(targets):
                if r >> bit & 1:
                    reflected = {reflect(p, i) for p in reflected} ^ stacks[i]
                    bad_links = {reflect(e, i) for e in bad_links}
            fixed = tuple(v ^ int(ij[0] == 0 and ij[1] in targets and
                                  bool(r >> targets.index(ij[1]) & 1))
                          for v, ij in zip(expected, pairs))
            assert flux(reflected) == fixed
            # Changing lifts adds a coboundary. A central defect on a link
            # affects its six faces. Arbitrary marks there have to disappear.
            lifted = reflected ^ coboundary(changes)
            bad = coboundary(bad_links)
            assert len(bad) == 12
            for stride in (2, 3, 4):
                marks = set(sorted(bad)[::stride])
                for reverse in (True, False):
                    assert decode(lifted ^ marks, bad, reverse) == fixed
                    checks += 1
    return checks


def weight(e):
    return sum((e >> j) & 1 for j in range(3))


def check_characters():
    checks = 0
    for a in range(1, 7):
        for b in range(6):
            for c in range(6):
                for d in range(6):
                    r = [a, b, c, d]
                    def walsh(v):
                        return sum((-1)**weight(e & v) * r[weight(e)] for e in range(8))
                    for v in (3, 5, 6):
                        assert walsh(v) == a-b-c+d
                    # Delete all twists incident on the first spatial axis.
                    projected = sum(walsh(v & 6)**2 for v in range(8))
                    assert projected == 8*((a+b)**2+2*(b+c)**2+(c+d)**2)
                    s, v = walsh(0), b+c
                    assert projected <= 8*((s-2*v)**2+2*v*v)
                    assert sum(walsh(j)**2 for j in range(8)) == 8*(a*a+3*b*b+3*c*c+d*d)
                    assert sum(r[p]*r[p ^ g] for p in range(4) for g in range(4)) == sum(r)**2
                    checks += 1
    return checks


def check_constant():
    # Exact vertices of the region in (p,q), subdivided by q/p.
    from fractions import Fraction as F
    expected = [F(11, 2), 6, F(503, 90), F(427, 72),
                F(146, 27), 6, F(247, 48), F(85, 16)]
    got = []
    for slope in (F(0), F(1, 4), F(1, 2), F(1)):
        for p in (F(1, 12)/(1+slope), min(F(1, 6), F(1, 4)/(1+slope))):
            q = slope*p
            assert 0 <= q <= p <= F(1, 6) and F(1, 12) <= p+q <= F(1, 4)
            u, v = 1-2*p-4*q, 1-4*p-4*q
            w = min(u, 1-4*p+4*q)
            j = min(u, (1+w)/2-2*p)
            assert min(u, v, w, j) >= 0
            got.append(1+w*w+2*v*v+2*u*u+2*j*j+128*(p*p+q*q))
    assert got == expected
    assert F(32, 1)/max(got) == F(16, 3)
    return len(got)


def check_symmetries():
    # The triangle signs are orientations on the selected unoriented
    # edges. A change of the orientation of an axis reverses its edges.
    from itertools import permutations, product, combinations
    axes = tuple(range(3))
    edges = list(combinations(axes, 2))
    checked = 0
    for active in product((False, True), repeat=3):
        chosen = [uv for i, uv in enumerate(edges) if active[i]]
        for e in product((0, 1), repeat=3):
            orbit = set()
            for perm in permutations(axes):
                if any(e[perm[i]] != e[i] for i in axes):
                    continue
                if any(tuple(sorted((perm[i], perm[j]))) not in chosen
                       for i, j in chosen):
                    continue
                for flips in product((0, 1), repeat=3):
                    orbit.add(tuple(flips[i] ^ flips[j] ^ int(perm[i] > perm[j])
                                    for i, j in chosen))
            assert len(orbit) == 2**len(chosen)
            checked += 1
    return checked


def check_dissemination():
    checks = 0
    for n in range(2, 65):
        for origin in range(2*n):
            occupied = {origin}
            while len(occupied) < 2*n:
                # Start at the first occupied cell of the contiguous arc.
                i = next(j for j in occupied if (j-1) % (2*n) not in occupied)
                left = {(i+k) % (2*n) for k in range(n)} & occupied
                both = left | {(2*i-1-j) % (2*n) for j in left}
                assert len(both) == min(2*n, 2*len(occupied))
                occupied = both
            checks += 1
    return checks


if __name__ == "__main__":
    print("SU(4) lifts and corrected flux checks", check_fluxes())
    print("Character and squared-sector identities", check_characters())
    print("Polygon vertices for 16/3", check_constant())
    print("Twist and electric-character orbits", check_symmetries())
    print("Chessboard dissemination tests", check_dissemination())
