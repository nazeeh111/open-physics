"""All local checks for a triangulation with one antipodal spine at each vertex."""
from collections import Counter
from itertools import combinations

from reduce import survivors
from contacts import Chart, Sphere, marked_image, pair


class SpineChart(Chart):
    def signature(self, flag, reverse):
        # A spine has valence 5 or 6. A nonspine has valence 5. Forget the
        # type of the opposite endpoint but retain the spine flag itself.
        return flag[0] in self.sphere.poles, super().signature(flag, reverse)[2]


def charts():
    for n in (12, 14):
        graph = Sphere(n)
        graph.poles = {n-2, n-1}
        graph.group = [g for g in graph.group if {g[i] for i in graph.poles} == graph.poles]
        assert len(graph.group) == 2*(n-2)
        seen = set()
        for mark in sorted(graph.markings()):
            if len(mark) != (n-2)//2 or mark in seen:
                continue
            x = SpineChart(graph, mark)
            assert not x.dodeca
            seen.update(marked_image(mark, g) for g in graph.group)
            yield x


def kind(x, i):
    if i in x.sphere.poles:
        return "V"
    (j,) = [b if i == a else a for a, b in x.mark if i in (a, b)]
    return "H" if (i-j) % (x.n-2) in (1, x.n-3) else "C"


def pattern(x):
    return "".join(kind(x, i) for i in range(x.n-2))


def pair_index(i):
    return i//2


def inspect(x, edges):
    n = x.n
    ring = n-2
    assert pattern(x) in {"H"*ring, "H"*(ring-4) + "CCCC", "HHCCCCHHCCCC"}
    assert all((2*j, 2*j+1) in x.mark for j in range(ring//2) if kind(x, 2*j) == "H")
    thin = pattern(x) == "HHCCCCHHCCCC"
    for i in range(n):
        for y, I, f in edges[x, i]:
            assert kind(x, i) == kind(y, I)
            if kind(x, i) != "C":
                assert (pattern(y) == "HHCCCCHHCCCC") == thin
            for j in x.sphere.N[i]:
                # C is a mod-two cocycle.
                assert (kind(x, i) == "C") ^ (kind(x, j) == "C") == (kind(y, f[j]) == "C")
            if kind(x, i) == "V":
                # In the local orientation, a pole of parity r has sign (-1)^r.
                # Parallel transport preserves the order of matched pairs
                # if and only if it preserves the local orientation.
                sign = -1 if i % 2 == I % 2 else 1
                for j in x.sphere.N[i]:
                    k = (j+2) % ring
                    assert (f[k] - f[j] - sign*2) % ring == 0

    def area(x, i, j):
        if max(i, j) >= x.n-2:
            return 0
        m = (x.n-2)//2
        return {0: 0, 1: 1, m-1: -1}[(pair_index(j)-pair_index(i)) % m]

    # In transverse coordinates adjacent unit directions have determinant
    # one. Verify the connection on every edge of each developed star.
    if not thin:
        for i in range(n):
            if kind(x, i) == "C":
                continue
            for y, I, f in edges[x, i]:
                sign = -(-1)**(i+I)
                for j in x.sphere.N[i]:
                    if kind(x, j) == "C":
                        continue
                    def twice_height(t, k):
                        return (2 if k >= t.n-2 else 1) * (-1)**k

                    assert sign*twice_height(y, f[j]) == (
                        twice_height(x, j) - twice_height(x, i) - area(x, i, j))
                    for k in x.sphere.N[i] & x.sphere.N[j]:
                        if kind(x, k) == "C":
                            continue
                        assert sign*area(y, f[j], f[k]) == (
                            area(x, j, k) - area(x, i, k) + area(x, i, j))

    # Each triangle with no C edge lies in the core. The vertical edge in a
    # tetrahedron of the core fixes its one-dimensional vertical direction.
    for t in x.sphere.cycles:
        if not t[0] < t[1] < t[2] or any(kind(x, i) == "C" for i in t):
            continue
        assert not thin
        vertical_edges = sum(i in x.sphere.poles for i in t)
        vertical_edges += sum(pair(i, j) in x.mark for i, j in combinations(t, 2))
        assert vertical_edges == 1
    for i in range(ring):
        if kind(x, i) != "H":
            continue
        for y, I, f in edges[x, i]:
            b = pair_index(i)
            other = 2*b + 1 - i % 2
            pole = ring + i % 2
            assert f[other] in y.sphere.poles
            assert (f[pole] ^ 1) == I
            # The two poles in the triangle (x,y,other) determine whether
            # the two local signs agree. The same sign is obtained at pole.
            orientation = -1 if i % 2 == I % 2 else 1
            assert (-1)**(f[other] % 2) * orientation == -(-1)**(i % 2)


def check():
    catalog = list(charts())
    assert len(catalog) == 8
    live, edges = survivors(catalog)
    assert {pattern(x) for x in live} == {
        "H"*10, "H"*12, "H"*6+"C"*4, "H"*8+"C"*4, "HHCCCCHHCCCC"}
    for x in live:
        inspect(x, edges)
    print("Five spine charts and all transition tests pass.")
    print("Spine charts", Counter(pattern(x) for x in live))


if __name__ == "__main__":
    check()
