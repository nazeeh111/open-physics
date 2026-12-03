"""Finite checks of time propagation in the even/temporal/odd Wilson sweep.

Times and heights are doubled integers. Signed displacements are lifted
one plaquette at a time, so a path may cross the periodic seam repeatedly.
"""
from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, product


def shift(x, direction, side):
    out = list(x)
    out[direction] = (out[direction] + 1) % side
    return tuple(out)


def quotient_link(x, direction):
    # Spatial translations of even spatial parity act transitively in each class.
    return (x[3], sum(x[:3]) % 2, direction)


def midtime(link):
    t, _, d = link
    return 2 * t + int(d == 3)


def height(link):
    t, _, d = link
    return 1 if d == 3 else 2 * (t % 2)


def color(link):
    t, p, d = link
    return height(link), d, p


def geometry(side):
    assert side >= 8 and side % 2 == 0
    neighbors = defaultdict(set)
    faces = 0
    for x in product(range(side), repeat=4):
        for i, j in combinations(range(4), 2):
            links = [quotient_link(x, i), quotient_link(shift(x, i, side), j),
                     quotient_link(shift(x, j, side), i), quotient_link(x, j)]
            assert len(set(map(color, links))) == 4
            for u, v in combinations(links, 2):
                dt = (midtime(v) - midtime(u) + side) % (2 * side) - side
                assert abs(dt) <= abs(height(v) - height(u))
                neighbors[u].add((v, dt))
                neighbors[v].add((u, -dt))
            faces += 1
    assert faces == 6 * side**4 and len(neighbors) == 8 * side
    for t, p, d in neighbors:
        # Spatial frame changes can permute directions and site parity.
        # The temporal origin parity is fixed. Even time shifts preserve it.
        for target_dir in ([3] if d == 3 else range(3)):
            for target_parity in (0, 1):
                assert height((t, p, d)) == height(((t + 2) % side, target_parity, target_dir))
        if d < 3:
            assert height(((t + 1) % side, p, d)) != height((t, p, d))
    return neighbors, faces


def advance(neighbors, reached, level):
    """Reachable maximal signed displacement after optionally visiting a stage.

    Arbitrarily many same-stage moves cover every proper-color order, and
    the edge check guarantees that such moves cost zero time displacement.
    """
    best = {v: 0 for v in neighbors if height(v) == level}
    for u, value in reached.items():
        for v, dt in neighbors[u]:
            if height(v) == level:
                best[v] = max(best[v], value + dt)
    queue = deque(best)
    while queue:
        u = queue.popleft()
        for v, dt in neighbors[u]:
            if height(v) == level:
                assert dt == 0
                if best[u] > best[v]:
                    best[v] = best[u]
                    queue.append(v)
    out = reached.copy()
    for v, value in best.items():
        out[v] = max(out.get(v, 0), value)
    return out


def check_motifs(neighbors):
    # Reverse every displacement as well, to check both directions of travel.
    for sign in (-1, 1):
        graph = {u: {(v, sign * dt) for v, dt in edges} for u, edges in neighbors.items()}
        reached = {}
        for copies in range(1, 6):
            for level in (0, 1, 2, 2, 1, 0):
                reached = advance(graph, reached, level)
            assert max(reached.values()) == 4 * copies
            terminal = max(value + dt for u, value in reached.items() for _, dt in graph[u])
            assert terminal == 4 * copies + 2


def check_gaussian(side):
    # The stationary periodization of the AR(1) covariance solves the
    # opposite-parity conditional regression equations with neighbor coefficient a.
    for r in (Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(4, 5)):
        a = r / (1 + r**2)

        def cov(i, j):
            d = (j - i) % side
            return (r**d + r**(side - d)) / (1 - r**side)

        for i in range(side):
            for j in range(1 - i % 2, side, 2):
                assert cov(i, j) == a * (cov(i - 1, j) + cov(i + 1, j))
        # Both conditional matrices have nonnegative entries and row sum 2a,
        # attained on constants. Their product has multiplier (2a)^2 there.
        gamma = 1 - (2 * a) ** 2
        assert gamma == ((1 - r**2) / (1 + r**2)) ** 2
        assert 1 + r**2 > 0
    # Clearing the denominator leaves a polynomial of degree at most four,
    # so agreement at the five distinct exact points certifies the identity.


if __name__ == "__main__":
    for side in (8, 10):
        graph, faces = geometry(side)
        check_motifs(graph)
        check_gaussian(side)
        print(f"L={side}: {faces} plaquettes, {len(graph)} link classes; "
              "1–5 forward/reverse sweeps and exact Gaussian identities passed")
