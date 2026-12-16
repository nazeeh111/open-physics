"""Independent finite contour controls for noisy parity recovery."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def neighbors(x):
    a,b = x
    return {(a+1,b),(a-1,b),(a,b+1),(a,b-1)}


def connected(seeds, region):
    seen = set(seeds)
    todo = list(seeds)
    while todo:
        for y in (neighbors(todo.pop()) & region) - seen:
            seen.add(y)
            todo.append(y)
    return seen


def dual_edge(x,y):
    a,b = x
    c,d = y
    return ((a+c+b-d,b+d+c-a),(a+c-b+d,b+d-c+a))


def checks():
    outer = set(product(range(-2,3),repeat=2))
    interior = set(product(range(-1,2),repeat=2))
    boundary = outer - interior
    z = (0,0)
    count = holes = ties = 0
    for pattern in product([False,True],repeat=len(interior)-1):
        wrong = {z} | {p for p,v in zip(sorted(interior-{z}),pattern) if v}
        component = connected({z},wrong)
        outside = connected(boundary,outer-component)
        filled = outer-outside
        assert connected({z},filled) == filled
        holes += int(filled != component)
        cut = [(x,y) for x in filled for y in neighbors(x) if y in outside]
        assert all(x in wrong and y not in wrong for x,y in cut)
        graph = Counter(v for x,y in cut for v in dual_edge(x,y))
        assert all(deg == 2 for deg in graph.values())
        assert sum(1 for (x,y) in cut if x[1] == y[1] == 0 and min(x[0],y[0]) >= 0)%2 == 1
        for errors in range(len(cut)+1):
            before = len(cut)-errors
            after = errors
            assert (before <= after) == (2*errors >= len(cut))
            ties += int(before == after)
        count += 1
    # A separate eight-site ring tests a hole not surrounding the origin
    # in the preceding enumeration.
    ring = interior-{z}
    assert connected(boundary,outer-ring) == boundary
    assert outer-connected(boundary,outer-ring) == interior
    for x in product([-1,1],repeat=4):
        y = tuple(-v for v in x)
        assert [x[i]*x[i-1] for i in range(4)] == [y[i]*y[i-1] for i in range(4)]
    # 2 sum_{q≥4} (q+1) z^q.
    t = Q(6,1000)
    bound = 2*t**4*(5-4*t)/(1-t)**2
    assert bound < Q(1,4)
    print(count,"center components,",ties,"half-error ties, one filled ring,",
          "16 unanchored sign controls, exact Peierls cost",bound)


if __name__ == "__main__":
    checks()
