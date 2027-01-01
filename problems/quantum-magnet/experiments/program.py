"""Finite tests of a mixed-radix spatial program. Standard Python, no input files.

The reduced examples exercise the identities in the program. They do not
verify thermal storage at large size. All counts use exact integers.
"""
from itertools import product
from random import Random


def v2(x, limit):
    return (x & -x).bit_length() - 1 if x else limit


def check_phases():
    """Test every color-origin choice on four reduced synchronous rulers."""
    checked = roots = endpoints = 0
    B, M, root = 2, 4, 2
    for depth in range(1, 5):
        length = root * M**depth
        positions = range(length)
        top = length.bit_length() - 1
        nu = [v2(x, top) for x in positions]
        R = [((x >> nu[x]) % M if M*x % length else 1) for x in positions]
        for x in positions:
            assert R[x] % 2 and (x % 2 == 0 or R[x] == x % M)
            if 2*M*x % length:
                assert R[2*x % length] == R[x]
        for choice in product(range(M), repeat=depth - 1):
            ranks = [0]*length
            color = [None]*length
            markers = list(range(B, length, M))
            groups = {x: [x] for x in positions}
            for j in range(1, depth + 1):
                assert len(markers) == length // M**j
                for index, x in enumerate(markers):
                    assert not ranks[x] and nu[x] == j
                    ranks[x] = j
                    if j < depth:
                        color[x] = (index + choice[j-1]) % M
                # Wire intervals must partition the previous anchors in order.
                new = {}
                for first in sorted(groups):
                    if (color[first] if j > 1 else first % M) != 0:
                        continue
                    lo = (markers[0] - first) % M**j
                    parent = (first + lo) % length
                    assert parent in markers and parent not in new
                    series = []
                    for d in range(M):
                        child = (first + d * M**(j-1)) % length
                        assert (color[child] if j > 1 else child % M) == d
                        series.extend(groups[child])
                    assert series == [(series[0]+a) % length for a in range(M**j)]
                    new[parent] = series
                    endpoints += 1
                groups = new
                if j < depth:
                    markers = sorted({B*x % length for x in markers if color[x] % 2 == 0})
            assert len(groups) == root
            assert len({v[0] % M**depth for v in groups.values()}) == 1
            assert ranks[0] == 0
            for t in positions:
                if t % M:
                    assert bool(ranks[t]) == (t % M == B)
                if t % 2 == 0:
                    assert bool(ranks[B*t % length]) == (
                        0 < ranks[t] < depth and color[t] % 2 == 0)
            for x, rank in enumerate(ranks):
                if not rank:
                    continue
                for t in positions:
                    y, z = (x + t) % length, (x + 2*t) % length
                    for u, s in ((t, y), (2*t % length, z)):
                        assert (ranks[s] == rank) == (ranks[s] > 0 and nu[u] > nu[x])
                    if ranks[z] == rank and ranks[y] != rank:
                        assert (2*root*t % length == 0) == (rank == depth)
                        if rank < depth:
                            assert (color[z] - color[x]) % M == R[t]
                        roots += 1
                    checked += 1
            # Truncation changes only the midpoint tests of the new last rank.
            for stop in range(1, depth):
                failures = sum(ranks[x] == stop and ranks[(x + 2*t) % length] == stop
                               and ranks[(x + t) % length] != stop and
                               2*root*t % length != 0
                               for x in positions if ranks[x] == stop for t in positions)
                assert failures == (length // M**stop)**2
    return checked, roots, endpoints


def check_large_anchors(rng):
    """Exercise wraparound on the full radices without enumerating a torus."""
    B, M, n = 2**60, 2**61, 0
    for depth in (2, 4, 8, 16):
        length = 64 * M**depth
        for repeat in range(8):
            offset, phase = B, rng.randrange(M)
            for j in range(1, depth + 1):
                spacing = M**j
                assert v2(offset, 0) == 60*j and 0 < offset < spacing
                for unused in range(20):
                    c = rng.randrange(length // spacing)
                    x = offset + c*spacing
                    t = (2*rng.randrange(length // spacing)+1)*spacing//2
                    z = (x + 2*t) % length
                    assert (z - offset) % spacing == 0
                    assert (128*t % length == 0) == (j == depth)
                    if j < depth:
                        assert ((z - offset)//spacing-c) % M == (t >> (61*j - 1)) % M
                        y = (x + (length//B)*rng.randrange(B)) % length
                        assert ((x-offset)//spacing-(y-offset)//spacing) % 2 == 0
                        expect = (B*(offset + (phase % 2)*spacing)) % (M*spacing)
                        assert (B*x % (M*spacing) == expect) == ((c + phase) % 2 == 0)
                    n += 1
                offset = B * (offset + (phase % 2)*spacing)
                phase = rng.randrange(M)
    return n


def coefficients(digits, p, B):
    """Evaluate the ordinary-word count by the forward recursion."""
    G, unit = 0, 1
    routine = []
    for d in digits:
        a = unit-G if d in (p-1, p+1) else G if d in (p, p+2) else unit
        routine.append(a)
        if d < p - 1:
            G += d*unit
        elif d >= p - 1 + B:
            G += (d-B)*unit
        else:
            G = (p-1)*unit
        unit *= B
    return routine


def verify_stream(x, y, a, r, coeffs):
    """Check the two pending values against the reverse recursion."""
    B, px, py = r**3, r+1, r*r+1
    G, H = coeffs
    target = sum(t*min(b, d) for t,b,d in zip(a,G,H))
    pending = [0, 0]
    total = 0
    for i in reversed(range(len(a))):
        digit = 0
        axis = int(G[i] > H[i])
        for k, (col,p) in enumerate(((x,px),(y,py))):
            d = col[i]
            digit += pending[k]*(d - min(B, max(0, d-p+1)))
            if p-1 <= d < p-1+B:
                pending[k] = 0
            if k == axis:
                if d in (p, p+2):
                    pending[k] = a[i]
                else:
                    digit += a[i]
                    if d in (p-1, p+1):
                        pending[k] = -a[i]
        assert abs(digit) <= (2*B+1)*(r-1)
        total = B*total + digit
        assert abs(total - target//B**i) <= 2*r+2
    assert total == target
    return target


def check_digits(rng):
    r, m = 2, 2
    M, B = 16, 8
    words = list(product(range(M), repeat=m))
    labels = list(product(range(r), repeat=m))
    X = [coefficients(x, r+1, B) for x in words]
    Y = [coefficients(y, r*r+1, B) for y in words]
    tests = 0
    for x, u in zip(words, X):
        for y, v in zip(words, Y):
            counts = {}
            for a in labels:
                z = verify_stream(x,y,a,r,(u,v))
                counts[z] = counts.get(z, 0) + 1
                tests += 1
            assert max(counts.values()) <= r*r
    for r in (2, 2**20):
        B, M, m = r**3, 2*r**3, 16
        for p in (r+1, r*r+1):
            for j in range(200):
                t = rng.randrange(M**m)
                for c in (t, M**m-1, (p+2)*M**(j % m)-1):
                    digits = lambda n: [(n//M**k) % M for k in range(m)]
                    f = coefficients(digits(c), p, B)
                    g = coefficients(digits(c+1), p, B)
                    assert sum(abs(a-b) for a,b in zip(f,g)) <= 1
        def make(p):
            return [rng.choice([rng.randrange(M),p-1,p,p+1,p+2]) for i in range(m)]
        for unused in range(1000):
            x, y = make(r+1), make(r*r+1)
            a = [rng.randrange(r) for j in range(m)]
            verify_stream(x, y, a, r,
                          (coefficients(x,r+1,B),coefficients(y,r*r+1,B)))
            tests += 1
    return tests


def check_residuals():
    """Exact two-bit example with noninvertible transfer and shifts.

    Variables represent deviations from a satisfying word. Contacts are
    vectors, each charged once if any component is wrong. We sum all
    assignments and check every mask of prescribed bad constraints.
    """
    def shift(x):
        return (x >> 1) | ((x & 1) << 1)
    def collapse(x):
        return (x & 1) ^ (x >> 1)
    edges = 10
    masses = [[0]*(1 << edges) for _ in range(2)]
    ground = 0
    for h0,h1,u0,u1,v0,v1,c0,c1 in product(range(4),repeat=8):
        residuals = (h0, h0^h1, collapse(h0)^u0, shift(u0)^u1, v0^u0,
                     v1^u1, shift(v0)^v1, c0^v0, c1^v1, shift(c0)^c1)
        mask = sum((a != 0) << i for i,a in enumerate(residuals))
        weight = 8**(edges-mask.bit_count())
        masses[0][mask] += weight
        masses[1][mask] += weight * (1 + int((c1 & 1) == (h0 >> 1)))
        ground += mask == 0
    assert ground == 1
    for mass in masses:
        for k in range(edges):
            for mask in range(1 << edges):
                if not mask & (1 << k):
                    mass[mask] += mass[mask | (1 << k)]
        for mask in range(1 << edges):
            assert mass[mask] * 2**mask.bit_count() <= mass[0]
    return 4**8, 2*(1 << edges)


def main():
    rng = Random(531783)
    print("Reduced anchor tests (pairs, missing midpoints, intervals)", *check_phases())
    print("Full-radix anchor tests", check_large_anchors(rng))
    print("Height transducer tests", check_digits(rng))
    print("Exact thermal test (assignments, subset bounds)", *check_residuals())


if __name__ == "__main__":
    main()
