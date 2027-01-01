"""Exact checks for sparse.tex. Standard library only, no solver or network.

The last test solves a smaller model twice. Its two costs are the projections
of the same sphere-pair kernel on labels varying along one coordinate.
It tests the separator recurrence, not the three-dimensional asymptotics.
"""
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def constants():
    """Check the constants with rational inequalities, using 3 < pi < 22/7."""
    assert 24 * 216 * 96 + 8 * 144 <= 2**19
    assert Fr(4, 3) * 2**19 < 2**20
    assert 2**20 + 2**19 + 2 * (6 * 2**19 + 48) + 3 <= 2**24
    root_upper = Fr(26, 15)
    assert root_upper**2 > 3 and (1 + 2 * root_upper)**3 < 100
    assert 6 + 18 * 27 * 12 == 5838
    n = 2**20
    assert Fr(1, 100) - Fr(5838, n) > Fr(1, 256)
    assert 13**3 * 2**24 < 2**36 and n**3 == 2**60
    assert 256 * 72 * Fr(22, 7) * root_upper < 2**17
    assert 2**17 * (n + 6) <= n**2
    assert (Fr(3, 2) + 1) * root_upper < 5
    assert Fr(3,2)*(1-Fr(2,9)) > 1  # density at radius h/2
    assert 42 + Fr(12,9) <= 44
    assert 6*(1-Fr(1,12)) == Fr(11,2)
    assert 44 + Fr(36,n*n) + Fr(6*54*7,11) < 256
    assert Fr(4,3) + 6 + 1 + 9 <= 18
    print("Area, palette and replacement bounds passed")


def add(x, axis, step=1, modulus=None):
    a = list(x)
    a[axis] += step
    if modulus:
        a[axis] %= modulus
    return tuple(a)


def nodes(cells, lengths):
    """Use the actual floor/ceiling subdivision, including noncubic children."""
    if len(set(cells.values())) == 1:
        return 0
    pieces = []
    for d in lengths:
        pieces.append(((0, d),) if d == 1 else ((0, d // 2), (d // 2, d)))
    total = 1
    for box in product(*pieces):
        dims = tuple(b - a for a, b in box)
        child = {x: cells[tuple(j + a for j, (a, b) in zip(x, box))]
                 for x in product(*(range(d) for d in dims))}
        total += nodes(child, dims)
    return total


def three_dimensional():
    # The actual n=2 torus. A shifted half-unit grid straddles patch faces.
    n = 2
    p = n**4
    side = p * n
    axes = range(3)
    points = tuple(product(range(side), repeat=3))
    patches = tuple(product(range(p), repeat=3))
    for shift in [0, 1, "wall"]:
        if shift == "wall":
            rng = Random(2718)
            labels = {}
            for x,y,z in points:
                move = rng.randrange(2) if x % 8 == 7 else 0
                labels[x,y,z] = (((x+move) % side)//8, y//8, z//8)
        else:
            labels = {x: tuple(((j + shift) % side) // 4 for j in x) for x in points}
        cut = sum(labels[x] != labels[add(x, j, modulus=side)]
                  for x in points for j in axes)
        inner = 0
        mixed = 0
        patch_names = {}
        for b in patches:
            cells = {z: labels[tuple(n * i + j for i, j in zip(b, z))]
                     for z in product(range(n), repeat=3)}
            patch_names[b] = frozenset(cells.values())
            mixed += len(patch_names[b]) > 1
            inner += sum(cells[x] != cells[add(x, j)]
                         for x in cells for j in axes if x[j] < n - 1)
        bad = sum(len(patch_names[b] | patch_names[add(b, j, modulus=p)]) > 1
                  for b in patches for j in axes)
        # For n=2 a mixed patch has exactly one internal tree node.
        charge = mixed + inner + n*n*(mixed+bad)
        assert cut <= inner + n*n*bad <= charge <= 2**24 * (p**3+n*n*p**2)
        if shift == "wall":
            assert cut <= 9*n**12
            assert charge <= 18 * (p**3 + n*n*p**2)
            assert len(set(labels.values())) == 64
            for start in range(p):
                visible = 0
                for x,y,z in points:
                    if x % 8 != 7 or (y//n-start) % p >= 8:
                        continue
                    left = labels[x-1,y,z]
                    right = labels[(x+1) % side,y,z]
                    assert left != right and labels[x,y,z] in (left,right)
                    visible += 1
                assert visible == 8*n**8
            print("n=2 independent wall choices", n**12, "face cuts", cut,
                  "charge", charge, "visible choices per y-strip", visible)
            continue
        assert cut == 3 * side**3 // 4
        assert len(set(labels.values())) == 512
        # Distinct names in each cubic neighborhood by separability.
        expanded_axis = Counter()
        for i in range(side):
            expanded_axis.update({((i + shift + j) % side) // 4
                                  for j in range(-n, n + 1)})
        assert max(expanded_axis.values())**3 == n**9
        print("n=2 shift", shift, "mixed", mixed, "face cuts", cut,
              "charge", charge, "maximum enlarged size", n**9)
    for k in [3, 5, 6, 9, 17]:
        cells = {x: sum(x) % 2 for x in product(range(k), repeat=3)}
        total = nodes(cells, (k,)*3)
        # An independent level count for a checkerboard.
        depth = (k-1).bit_length()
        expected = sum((2**j)**3 - max(0, 2**(j+1)-k)**3 for j in range(depth))
        assert total == expected
    print("Five non-dyadic checkerboard trees passed")


def route(x, side):
    """The binary address of the separator containing x. The root has address ()."""
    if min(x) < 8:
        return ()
    lengths = [side-8]*3
    pos = [u-8 for u in x]
    path = [0]
    while max(lengths) >= 64:
        q = max(lengths)
        a = lengths.index(q)
        j = (q+3)//4
        if j <= pos[a] < j+8:
            break
        if pos[a] < j:
            path.append(0)
            lengths[a] = j
        else:
            path.append(1)
            lengths[a] = q-j-8
            pos[a] -= j+8
    return tuple(path)


def scope_test():
    rng = Random(314159)
    for n in [2, 3, 5, 8]:
        p = n**4
        for _ in range(1500):
            x = tuple(rng.randrange(p) for _ in range(3))
            y = tuple((v+rng.randint(-6, 6)) % p for v in x)
            a, b = sorted((route(x, p), route(y, p)), key=len)
            assert b[:len(a)] == a
    print("6000 periodic interaction scopes lie on one path")


# A reduced nine-site cycle. The root removes two strips of width two.
# Two children of lengths two and three remain. No term couples them.
N = 9
ROOT = (0, 1, 4, 5)
LCHILD = (2, 3)
RCHILD = (6, 7, 8)
SITES = range(N)
CAP = 5
INF = 10**6


def words(size, used=0):
    """All partitions with ties to any of 'used' active names allowed."""
    if not size:
        yield ()
        return
    for i in range(used+1):
        for suffix in words(size-1, max(used, i+1)):
            yield (i,) + suffix


def scopes():
    def owner(s):
        left = not set(LCHILD).isdisjoint(s)
        right = not set(RCHILD).isdisjoint(s)
        assert not (left and right)
        return 1 if left else (2 if right else 0)
    pairs = [[] for _ in range(3)]
    enlarged = [[] for _ in range(3)]
    for i in SITES:
        for d in [1, 2]:
            j = (i+d) % N
            pairs[owner((i, j))].append((i, j, d))
        ring = ((i-1) % N, i, (i+1) % N)
        enlarged[owner(ring)].append(ring)
    return pairs, enlarged


PAIRS, ENLARGED = scopes()


def brute(costs, price):
    """No separators, including all partitions that bridge the children."""
    minima = [INF]*(N+1)
    count = 0
    for w in words(N):
        count += 1
        changes = sum(w[i] != w[i-1] for i in SITES)
        cost = changes*costs[0] + costs[1]*sum(w[i] != w[i-2] for i in SITES)
        if price is None:
            if any(sum(label in (w[i-1], w[i], w[(i+1) % N]) for i in SITES) > CAP
                   for label in set(w)):
                continue
        else:
            cost += price * sum(max(0, w.count(i)-CAP) for i in set(w))
        minima[changes] = min(minima[changes], cost)
    assert count == 21147
    return minima


def solve(costs, price):
    """Retire private names locally and active names only at the parent."""
    best = [INF]*(N+1)
    def retire(k):
        return (INF if k > CAP else 0) if price is None else price * max(0, k-CAP)
    for root_word in words(len(ROOT)):
        active = max(root_word)+1
        root = dict(zip(ROOT, root_word))
        def terms(which, labels):
            counts = Counter()
            if price is None:
                for scope in ENLARGED[which]:
                    counts.update({labels[x] for x in scope})
            else:
                counts.update(labels[i] for i in [ROOT,LCHILD,RCHILD][which])
            cost = sum(costs[d-1] for i,j,d in PAIRS[which] if labels[i] != labels[j])
            cuts = sum(d == 1 and labels[i] != labels[j] for i,j,d in PAIRS[which])
            cost += sum(retire(k) for i,k in counts.items() if i >= active)
            return cuts, cost, tuple(counts[i] for i in range(active))
        def table(which, child):
            values = {}
            for w in words(len(child), active):
                cuts,cost,vector = terms(which, root | dict(zip(child,w)))
                key = (cuts,vector)
                values[key] = min(values.get(key, INF),cost)
            return values
        d0,c0,r = terms(0, root)
        left,right = table(1,LCHILD), table(2,RCHILD)
        for (d1,u),c1 in left.items():
            for (d2,v),c2 in right.items():
                val = c0+c1+c2+sum(retire(a+b+c) for a,b,c in zip(r,u,v))
                d = d0+d1+d2
                best[d] = min(best[d],val)
    return best


def shift_cost(t, d):
    """Four times the unordered cost at shift d, integrating each quadratic."""
    def value(z):
        return (2*t-z) * max(0, 1-abs(z-d)) / (4*t*t)
    points = sorted({Fr(0), 2*t} | {Fr(j) for j in range(d-1, d+2) if 0 < j < 2*t})
    integral = sum((b-a)*(value(a)+4*value((a+b)/2)+value(b))/6
                   for a,b in zip(points, points[1:]))
    return 24*integral/t


def recurrence_test():
    assert [shift_cost(Fr(1,3),d) for d in [1,2,3]] == [8,0,0]
    assert [shift_cost(Fr(1),d) for d in [1,2,3]] == [6,1,0]
    for costs, price in [((8,0),32), ((6,1),32), ((8,0),None), ((6,1),1)]:
        expected = brute(costs,price)
        actual = solve(costs,price)
        assert actual == expected
        assert min(actual) < INF
        print("Cycle weights", costs, "price", price if price is not None else "cap",
              "costs by exact cut count", [v if v < INF else "-" for v in actual])
    print("All four spectra agree with 21147 unrestricted partitions each")


if __name__ == "__main__":
    constants()
    three_dimensional()
    scope_test()
    recurrence_test()
