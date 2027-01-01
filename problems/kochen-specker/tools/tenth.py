"""Check the rational margins and exercise the label map on exact input."""
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")


def arithmetic():
    assert 11**500 < 10**500 * 2**69
    for n in (30, 31):
        e = F(69, 500)
        B = e/4+e**2/16
        C = e**2/4
        D = 7*e/4+3*e**2/16
        assert C < B and 4*e < 1 and D < F(1, 2)
        assert 1-5*e/4-e**2/8 > e/2
        assert max(5*e/4+e**2/4, B+e/2, 3*e/4+7*e**2/16,
                   B+3*e/2, B+3*e/2+e**2/8) <= D
        high = 0
        checks = 0
        for W in range((n-9)//2+1):
            assert 2*W*B < 1
            for p in range(1, W+1):
                pin = B+e/2 if W >= 10 and p == 1 else D
                for m in range(W-p+1):
                    length = (1, 2)[m] if m <= 1 else 2*m-1
                    # Pay each edge at B unless the extremal walk
                    # is odd and returns to the same pin.
                    cost = 2*pin+length*B
                    if m >= 3:
                        cost -= B-C
                    if m == 9 and p == 2:
                        # Only the bipartite graph in Section 4 can arise.
                        assert W == 11 and n == 31
                        cost = max(2*pin+14*B, 2*(pin+6*B+e**2/8), 4*B)
                    assert cost < 1
                    high = max(high, cost, 2*W*B)
                    checks += 1
        print("Order", n, "checked", checks, "budgets, maximum", high)


def signs():
    # Normalise each projective octant by its first coordinate.
    octants = set((1, b, c) for b, c in product((1, -1), repeat=2))
    counts = {}
    for c in range(5):
        for omissions in combinations(octants, c):
            Z = octants.difference(omissions)
            planes = {(i, w[i-1]*w[i-2]) for w in Z for i in range(3)}
            need = 3*c+3*int(bool(Z))+len(planes)
            counts[c] = min(need, counts.get(c, need))
    assert list(counts.values()) == [9, 12, 14, 15, 12]
    print("Mandatory fixed rays", list(counts.values()))


def example():
    data = json.loads(Path("cert/upper.json").read_text())["rays"]
    assert len(data) == 31
    def encode(row):
        assert set(map(abs, row)) <= {0, 1, 2}
        return [(1 if x > 0 else -1, abs(x)-1) if x else (0, 0) for x in row]
    def adjacent(x, y):
        terms = [(s*t, (i+j) % 5) for (s, i), (t, j) in zip(x, y) if s*t]
        if not terms:
            return True
        if len(terms) == 2:
            (a, b), (c, d) = terms
            return a == -c and b == d
        return len(terms) == 3 and any(terms.count((a, b)) == 2 and
                (-a, (b+1) % 5) in terms for a, b in terms)
    count = 0
    for x, y in combinations(data, 2):
        yes = not sum(a*b for a, b in zip(x, y))
        assert yes == adjacent(encode(x), encode(y))
        count += yes
    assert count == 71
    print("All 465 pairs map to the correct relation, including 71 edges.")


def fixtures():
    # Exercise nonzero imbalance at an all-full basis and a contact
    # between two different types of mate pairs.
    def dot(u, v):
        return sum(a*b for a, b in zip(u, v))
    def test(data, rows):
        assert len(rows) == len(data)
        edges = gaps = 0
        for (x, a), (y, b) in combinations(zip(data, rows), 2):
            assert dot(x, y)**2 < dot(x, x)*dot(y, y)
            if dot(x, y):
                continue
            edges += 1
            terms = [(i*j, h+k) for i, j, h, k in zip(x, y, a, b) if i*j]
            if len(terms) == 2:
                assert terms[0][1] == terms[1][1]
            elif terms:
                assert len(terms) == 3
                terms.sort(key=lambda p: abs(p[0]))
                (u, z), (v, w), (r, q) = terms
                assert u*v > 0 and v*r < 0 and z == w == q-1
                assert 10*abs(v) <= 11*abs(u)
                gaps += int(abs(u) < abs(v))
        assert gaps > 0
        return edges

    k = 1001
    R = [(1, -2, -2), (-2, 1, -2), (-2, -2, 1)]
    G = [((k*k-1)*x-2*k*y, 2*k*x+(k*k-1)*y, (k*k+1)*z) for x, y, z in R]
    assert test(G, [(-1, 0, 0), (0, -1, 0), (0, 0, -1)]) == 3
    G = [(0, 22, -21), (13, 21, 22), (925, -273, -286),
         (0, 0, 1), (21, -13, 0), (13, 21, 0)]
    rows = [(0, 0, 0), (2, 0, 0), (-1, 0, 0), (0, 0, 0), (-2, 0, 0), (2, 0, 0)]
    assert test(G, rows) == 7
    print("Checked a perturbed full triple and contacting full and planar pairs.")


if __name__ == "__main__":
    arithmetic()
    signs()
    example()
    fixtures()
