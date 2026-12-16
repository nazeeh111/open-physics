"""Exact finite algebra and geometry checks for dual-twists.tex (Python 3).

The integer matrices in the last test are the actual binary cellular
curvature and background maps, including periodic seams. No packages needed.
"""

edges = [(0, 1), (0, 2), (0, 3), (2, 3), (1, 3), (1, 2)]


def permutations(items):
    if not items:
        yield ()
    for i, x in enumerate(items):
        for tail in permutations(items[:i]+items[i+1:]):
            yield (x,)+tail


def permute(mask, p):
    out = 0
    for j, (a, b) in enumerate(edges):
        if mask >> j & 1:
            out |= 1 << edges.index(tuple(sorted((p[a], p[b]))))
    return out


def weight(x):
    return bin(x).count("1")


def sign(x):
    return (-1)**weight(x)


def pairing(A, B):
    return sign((A >> 3) & B) * sign((B >> 3) & A)


def verify_twists():
    pf = [sign(B & (B >> 3)) for B in range(64)]
    permutations4 = [[permute(B, p) for B in range(64)]
                     for p in permutations((0, 1, 2, 3))]
    assert all(pf[B] == pf[P[B]] for B in range(64) for P in permutations4)
    assert all(pairing(A, B) == pf[A ^ B] * pf[A] * pf[B]
               for A in range(64) for B in range(64))
    for theta in (0, 1):
        for A in range(64):
            a, u = A >> 3, A & 7
            for b in range(8):
                for e in range(8):
                    result = sum(sign(e & v)*pf[8*b+v]**theta*pairing(A, 8*b+v)
                                 for v in range(8))
                    assert result == 8*sign(u & b)*(e == (a ^ (theta*b)))
    # Orbit sums for exchangeable probabilities. The four extremal orbits
    # generate all such weights over the real numbers by linearity.
    integer_choices = []
    for j in range(4):
        orbit = [eta for eta in range(8) if weight(eta) == j]
        W = [sum(sign(eta & B & (B >> 3)) for eta in orbit) for B in range(64)]
        assert all(W[B] == W[P[B]] for B in range(64) for P in permutations4)
        nums = []
        for b in range(8):
            for e in range(8):
                numerator = sum(sign(v & e)*W[8*b+v] for v in range(8))
                assert numerator == 8*sum((eta & b) == e for eta in orbit)
                nums.append(numerator//8)
        if all(num % len(orbit) == 0 for num in nums):
            integer_choices.append(j)
    assert integer_choices == [0, 3]
    # Distinct graph classes after permutations and removing unpaired edges.
    classes = set()
    for B in range(64):
        paired = B & (B >> 3)
        canonical = min(P[9*paired] for P in permutations4)
        classes.add(canonical)
    assert len(classes) == 4
    return 2*64*8*8


def verify_orbits():
    count = 0
    for b in range(8):
        flips = [b & (7 ^ (1 << j)) for j in range(3)]
        for e in range(8):
            for first in range(8):
                orbit = {first}
                for f in flips:
                    orbit |= {m ^ f for m in orbit}
                if b == 7:
                    i, j = next((x, y) for x in range(3) for y in range(x)
                                if ((e >> x) & 1) == ((e >> y) & 1))
                    p = [0, 1, 2, 3]
                    p[i+1], p[j+1] = p[j+1], p[i+1]
                    reversed_mask = 0
                    for x, y in edges[3:]:
                        if p[x] > p[y]:
                            k = edges[3:].index((p[y], p[x]))
                            reversed_mask |= 1 << k
                    assert weight(reversed_mask) % 2 == 1
                    assert permute(e, p) == e
                    orbit |= {permute(m, p) ^ reversed_mask for m in orbit}
                assert len(orbit) == 2**weight(b)
                count += 1
    return count


def verify_reflections():
    count = 0
    for length in range(4, 100):
        k = length//2
        for origin in range(length):
            occupied = {origin}
            while len(occupied) < 2*k:
                a = next(i for i in occupied if (i-1) % length not in occupied)
                half = {(a+j) % length for j in range(k)} & occupied
                reflected = {(2*a-1-i) % length for i in half}
                fixed = {(a+k) % length} & occupied if length % 2 else set()
                updated = half | reflected | fixed
                assert len(updated) >= min(2*k, 2*len(occupied))
                occupied = updated
            if len(occupied) < length:
                assert length == 2*k+1
                gap = next(i for i in range(length) if i not in occupied)
                a = (gap+1) % length
                half = {(a+j) % length for j in range(k)} & occupied
                fixed = {(a+k) % length} & occupied
                occupied = half | {(2*a-1-i) % length for i in half} | fixed
            assert len(occupied) == length
            count += 1
    return count


def rank2(rows):
    basis = {}
    for value in rows:
        while value:
            p = value.bit_length()
            if p not in basis:
                basis[p] = value
                break
            value ^= basis[p]
    return len(basis)


def check_flat(lengths):
    volume = 1
    stride = []
    for size in lengths:
        stride.append(volume)
        volume *= size

    def advance(x, i, by):
        s = stride[i]
        old = (x//s) % lengths[i]
        return x+s*((old+by) % lengths[i]-old)

    def face(x, i, j):
        return 1 << (6*x+edges.index(tuple(sorted((i, j)))))

    links = []
    stacks = [0]*6
    for x in range(volume):
        for i in range(4):
            links.append(sum(face(x, i, j)+face(advance(x, j, -1), i, j)
                             for j in range(4) if i != j))
        for k, (i, j) in enumerate(edges):
            if (x//stride[i]) % lengths[i] == (x//stride[j]) % lengths[j] == 0:
                stacks[k] |= face(x, i, j)
    rank = rank2(links)
    assert rank == 3*volume-3
    assert rank2(links+stacks) == rank+6
    return rank


if __name__ == "__main__":
    print("Polarized Fourier coefficients", verify_twists())
    print("Magnetic and electric orbit tests", verify_orbits())
    print("Even and odd chessboard tests", verify_reflections())
    for t in (2, 3, 4):
        shape = (t, 4, 4, 4)
        print("Binary curvature rank", shape, check_flat(shape), "plus six twist classes")
