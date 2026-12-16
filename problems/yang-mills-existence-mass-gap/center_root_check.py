#!/usr/bin/env python3
"""Controls for center-root.tex using only the Python standard library.

Integral Weyl closures, rational Cartan classes, quotient characters and
Sturm counts are exact. The separate Lipschitz probe uses floating point.
These finite checks do not estimate any Wilson transfer eigenvalue.
"""

from fractions import Fraction
from itertools import product
from math import cos, log, pi, sin, sqrt


def cartan(kind, n):
    """A_ij = alpha_i(alpha_j^vee); indices here start at zero."""
    a = [[2*int(i == j) for j in range(n)] for i in range(n)]

    def bond(i, j):
        a[i][j] = a[j][i] = -1

    if kind in "DE":
        start = 1
        arms = (n-3, 1, 1) if kind == "D" else (n-4, 2, 1)
        for length in arms:
            prev = 0
            for j in range(start, start+length):
                bond(prev, j)
                prev = j
            start += length
        assert start == n
    else:
        for i in range(n-1):
            bond(i, i+1)
        if kind == "B":
            a[-2][-1] = -2
        if kind == "C":
            a[-1][-2] = -2
        if kind == "F":
            a[1][2] = -2
        if kind == "G":
            a[1][0] = -3
    return a


def inverse(a):
    n = len(a)
    b = [[Fraction(x) for x in row] + [Fraction(j == i) for j in range(n)]
         for i, row in enumerate(a)]
    determinant = 1
    for j in range(n):
        t = b[j][j]
        assert t > 0
        determinant *= t
        b[j] = [x/t for x in b[j]]
        for i in range(n):
            if i != j:
                k = b[i][j]
                if k:
                    b[i] = [x-k*y for x, y in zip(b[i], b[j])]
    return determinant, [row[n:] for row in b]


def dot(x, y):
    return sum(i*j for i, j in zip(x, y))


def roots(a):
    """Breadth-first Weyl closure under all simple reflections."""
    n = len(a)
    cols = list(zip(*a))
    queue = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    seen = set(queue)
    for row in queue:
        for j in range(n):
            d = dot(row, cols[j])
            r = row[:j]+(row[j]-d,)+row[j+1:]
            if r not in seen:
                seen.add(r)
                queue.append(r)
        assert len(seen) <= max(240, 2*n*n)
    pos = [r for r in seen if min(r) >= 0]
    assert len(pos)*2 == len(seen)
    assert all(tuple(-x for x in r) in seen for r in pos)
    return pos


def expected(g, n):
    if g == "A":
        return n*(n+1)//2, [k*(n+1-k) for k in range(1, n+1)]
    if g == "B":
        return n*n, [2*n-1]
    if g == "C":
        return n*n, [n*(n+1)//2]
    if g == "D":
        return n*(n-1), [2*(n-1), n*(n-1)//2, n*(n-1)//2]
    return {("E", 6): (36, [16, 16]), ("E", 7): (63, [27]),
            ("E", 8): (120, []), ("F", 4): (24, []), ("G", 2): (6, [])}[g, n]


def root_checks():
    counts = [0, 0, 0, 0]
    rows = [(g, n) for g, first in zip("ABCD", (1, 2, 2, 4))
            for n in range(first, 13)]
    rows.extend([("E", 6), ("E", 7), ("E", 8), ("F", 4), ("G", 2)])
    for g, n in rows:
        a = cartan(g, n)
        p = roots(a)
        determinant, inv = inverse(a)
        num, targets = expected(g, n)
        assert len(p) == num
        assert determinant == len(targets)+1
        highest = max(p, key=sum)
        assert all(all(v <= h for v, h in zip(u, highest)) for u in p)
        if g == "E":
            assert highest == {6: (3, 2, 1, 2, 1, 2), 7: (4, 3, 2, 1, 3, 2, 2),
                               8: (6, 5, 4, 3, 2, 4, 2, 3)}[n]

        def residue(v):
            return tuple(dot(row, v) % 1 for row in inv)

        zero = (0,)*n
        classes = {zero: 0}
        for i in range(n):
            if max(r[i] for r in p) == 1:
                x = tuple(int(i == j) for j in range(n))
                c = residue(x)
                assert c not in classes
                classes[c] = sum(r[i] for r in p)
        assert sorted(classes.values()) == sorted([0]+targets)
        if g == "D":
            orders = sorted(max(x.denominator for x in c if x) for c in classes if c != zero)
            assert orders == ([2, 4, 4] if n % 2 else [2, 2, 2])
        # Independent direct enumeration of the two norm tests in low ranks.
        if n <= 4:
            absolute = dict.fromkeys(classes, 10**9)
            square = absolute.copy()
            for v in product(range(-2, 3), repeat=n):
                c = residue(v)
                vals = [dot(r, v) for r in p]
                absolute[c] = min(absolute[c], sum(map(abs, vals)))
                square[c] = min(square[c], sum(x*x for x in vals))
                counts[3] += 1
            assert absolute == square == classes
        counts[0] += 1
        counts[1] += len(p)
        counts[2] += len(targets)
    print("Exact root data: %d diagrams, %d positive roots, %d nonzero classes,"
          " %d directly enumerated coweights" % tuple(counts))


def quotient_checks():
    num_quotients = num_characters = non_minimal = 0
    # Factor counts including odd D, even D, A, and products. Overall
    # scales are fixed rational factors. Coordinates are additive.
    families = [
        ((4, 2, 3), lambda x: (0, 15, 10, 15)[x[0]]+3*x[1]+2*x[2]*(3-x[2])),
        ((2, 2, 2), lambda x: (0, 14, 28, 28)[x[0]+2*x[1]]+5*x[2]),
        ((4, 4), lambda x: (0, 21, 12, 21)[x[0]]+x[1]*(4-x[1])),
        ((6, 2), lambda x: x[0]*(6-x[0])+6*x[1]),
    ]
    for shape, cost in families:
        elems = list(product(*(range(n) for n in shape)))
        origin = elems[0]

        def add(x, y):
            return tuple((a+b) % n for a, b, n in zip(x, y, shape))

        def pair(x, y):
            return sum(Fraction(a*b, n) for a, b, n in zip(x, y, shape)) % 1

        def closure(points):
            group = {origin}
            for x in points:
                if x in group:
                    continue
                base = list(group)
                y = x
                while y not in group:
                    group.update(add(y, z) for z in base)
                    y = add(y, x)
            return frozenset(group)

        queue = [frozenset([origin])]
        for k in queue:
            for x in elems:
                if x not in k:
                    new = closure([*k, x])
                    if new not in queue:
                        queue.append(new)
        table = {(x, y): pair(x, y) for x in elems for y in elems}
        for kernel in queue:
            num_quotients += 1
            chars = [x for x in elems if all(not table[x, y] for y in kernel)]
            assert len(chars)*len(kernel) == len(elems)
            price = {x: min(cost(add(x, z)) for z in kernel) for x in elems}
            exponents = []
            for chi in chars:
                if chi == origin:
                    continue
                full = min(price[x] for x in elems if table[chi, x])
                single = min(cost(x) for x in elems
                             if sum(t != 0 for t in x) == 1 and table[chi, x])
                assert full == single > 0
                exponents.append(full)
                num_characters += 1
            for r in set(price.values()):
                small = closure([x for x in elems if price[x] <= r])
                assert (1+sum(d > r for d in exponents))*len(small) == len(elems)
            if exponents and max(exponents) > min(p for p in price.values() if p):
                non_minimal += 1
    assert non_minimal
    print(f"Exact quotients: {num_quotients} kernels, {num_characters} charged characters,"
          f" {non_minimal} generation thresholds exceeding the least wall cost")


def sturm(m, a, b, x):
    """Signs of det(xI-J_j) for the leading j by j submatrices.

    Multiply the j-th determinant by the j-th power of the denominator.
    Sign changes count eigenvalues strictly above x away from roots.
    """
    p, q = x.numerator, x.denominator
    u, v = 0, 1
    last = 1
    changes = 0
    for j in range(m):
        t = 3 + a*int(j == 0) + b*int(j == m-1)
        u, v = v, (p-t*q)*v-q*q*u
        if v != 0:
            sign = 1 if v > 0 else -1
            changes += int(sign != last)
            last = sign
    return changes, v == 0


def sharp_checks():
    n = 0
    for m in [*range(3, 33), 40, 64, 96, 128]:
        target, err = Fraction(11, 2), Fraction(1, 2**m)
        for a, b in [(2, 1), (2, 0), (1, 0), (1, 1)]:
            assert sturm(m, a, b, 0) == (m, False)
            assert sturm(m, a, b, target+err) == (0, False)
            assert sturm(m, a, b, target-err) == (int(a == 2), False)
        assert sturm(m, 1, 1, 5) == (0, True)
        # Strict separation of the second eigenvalues, at inverse-square scale.
        low = 5-Fraction(3, m*m)
        high = 5-Fraction(1, m*m)
        if m >= 6:
            low = 5-Fraction(5, 2*m*m)
            assert sturm(m, 2, 1, low) == (1, False)
        assert sturm(m, 1, 0, low) == (1, False)
        assert sturm(m, 1, 0, high) == (0, False)
        for b in (0, 1):
            assert sturm(m, 2, b, high) == (1, False)
        n += 1
    print(f"Exact sharpness test: {n} path lengths through m=128 by integer Sturm counts")


def coordinate_check():
    """Floating-point diagnostics on the continuous invariant map."""
    tested = 0
    vals = [0j, 1+0j, 1j, 2-3j, 0.004+0.003j, 0.0001j, 8-3j, -4+0j, 64j]
    for A in (1.1, 2, 4, 10, 100):
        b = pi/(2*log(A))
        bound = sqrt(1+b*b)

        def image(v, w):
            if not v or abs(w) >= A*A*abs(v):
                return 0j, abs(w)
            t = abs(w)/abs(v)
            angle = 0 if t <= A else b*log(t/A)
            return w*v.conjugate()/abs(v)*cos(angle), abs(w)*sin(angle)

        for v, w, z in product(vals, repeat=3):
            x, y = image(v, w)
            assert abs(abs(x)**2 + y*y - abs(w)**2) <= 1e-10
            assert image(1j*v, 1j*w) == (x, y)
            for new, delta in ((image(v, z), abs(w-z)), (image(z, w), A*A*abs(v-z))):
                assert abs(x-new[0])**2+(y-new[1])**2 <= (bound*delta)**2+1e-10
                tested += 1
    print(f"Floating-point diagnostic: {tested} coordinate Lipschitz comparisons including zeros")


if __name__ == "__main__":
    root_checks()
    quotient_checks()
    sharp_checks()
    coordinate_check()
