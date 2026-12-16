#!/usr/bin/env python3
"""Finite controls for cyclic-multiplicity.tex. Standard Python, no floating point."""
from itertools import product
from math import gcd, prod


def order(x, q):
    return q // gcd(x, q)


def orbit_checks():
    cases = 0
    sizes = {}
    for q in (2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 24, 25, 27, 32, 45):
        # Maximal order and all lower-order types. A base b_i has the
        # same additive stabilizer under increments q*a_i as its gcd with q.
        n = q*q
        squares = {a*a % n for a in range(n) if gcd(a, n) == 1}
        flag = [1+q*a in squares for a in range(q)]
        kappa = 1 if q % 2 or q % 8 == 0 else 2
        assert kappa * sum(flag) == q
        # For each coordinate independently, record its possible shifts
        # together with the two possible square classes.
        ds = [b for b in range(1, q+1) if not q % b]
        choices = {}
        for b in ds:
            u = {}
            for a in range(q):
                x = a*b % q
                u.setdefault(x, set()).add(int(not flag[a]))
            assert len(u) == order(b, q)
            choices[b] = list(map(frozenset, u.values()))
        for b in product(ds, repeat=3):
            total = prod(order(t, q) for t in b)
            reached = sum(
                any(not sum(x) % 2 for x in product(*t))
                for t in product(*(choices[t] for t in b)))
            assert kappa*reached >= total
            if q in (2, 4):
                assert reached * (1 if any(a % q == 0 for a in b) else 2) == total
            if b == (1, 1, 1):
                sizes[q] = reached
            cases += 1
    return cases, sizes


def cross_checks():
    # The full Fourier relation on a delta function, for all three
    # choices of exchanged axis. The character sums can be reduced
    # to equality of the single surviving exponent modulo q^2.
    count = failures = 0
    for q in (2, 3, 4, 5, 6, 9, 12):
        n = q*q
        for seed in range(1, 83):
            sides = [(seed*(j+j*j+3)+j**3+1) % n for j in range(6)]
            h = [(j*seed**2 + 3*seed+j**2+3) % n for j in range(3)]
            for i in range(3):
                j, k = [x for x in range(3) if x != i]
                m, t = sides[:3], sides[3:]
                w1 = (-h[i]) % n
                u2, u3 = t[k], t[j]
                x = sum(y*z for y,z in zip(t,h)) % n
                y = h[j]*u3+h[k]*u2+w1*(-t[i])
                for w2,w3 in ((0,0),(1,0),(0,1),(seed,3*seed+2)):
                    z = -w2*m[k]-w3*m[j]+w2*m[k]+w3*m[j]
                    assert (y+z) % n == x
                    failures += (h[j]*u3+h[k]*u2+w1*t[i]+z) % n != x
                    count += 1
    assert failures
    return count, failures


def seam_checks():
    count = failures = 0
    for q in range(2, 12):
        for v, mark, shift, e in product(range(q), range(q), range(q), range(q*q)):
            # The lifted representative g=v+q l adds l to the
            # corrected strip reading. Its contribution cancels.
            g = v+q*shift
            lhs = e*(g-q*(mark+shift))
            rhs = e*(v-q*mark)
            assert (lhs-rhs) % (q*q) == 0
            failures += (e*(g+q*(mark+shift))-rhs) % (q*q) != 0
            count += 1
    assert failures
    return count, failures


def digit_checks():
    # Unweighted and nonuniform alphabets. Generate sums of
    # coordinate indicators and independently count their support.
    elementary = 0
    for alph in ((2, 2, 2), (2, 3, 2), (2, 3, 5), (2, 2, 3, 3)):
        points = list(product(*(range(n) for n in alph)))
        masks = [tuple(i for i in range(len(alph)) if z >> i & 1)
                 for z in range(1 << len(alph))]
        for M in sorted({prod(alph[i] for i in mask) for mask in masks}):
            allowed = [mask for mask in masks if prod(alph[i] for i in mask) <= M]
            fs = [tuple(int(tuple(p[i] for i in mask) == z) for p in points)
                  for mask in allowed for z in product(*(range(alph[i]) for i in mask))]
            threshold = len(points) // M
            assert min(sum(f) for f in fs) == threshold
            for i, f in enumerate(fs):
                for c in (1,-1,2,-2):
                    h = fs[(i*i + 7*c) % len(fs)]
                    size = sum(x+c*y != 0 for x,y in zip(f,h))
                    assert not size or size*M >= len(points)
                    elementary += 1
    return elementary


def geometry_checks():
    cases = 0
    for q in (2, 3, 4, 6, 8, 9, 12, 18, 24, 30):
        div = [a for a in range(1, q+1) if not q % a]
        for x,y,z,u,v,w in product(div, repeat=6):
            M = x*y*z
            if max(x*v*w, y*u*w, z*u*v) <= M:
                assert u*v*w <= M
                cases += 1
    return cases


def two_power_checks():
    # Enumerate every subgroup of (Z/q)^3, checking the decisive
    # rigidity at equality in the three order-pair inequalities.
    count = exact = 0
    for q in (2, 4):
        elems = list(product(range(q), repeat=3))
        first = frozenset({(0,0,0)})
        spans = {first}
        todo = [first]
        while todo:
            A = todo.pop()
            for x in elems:
                if x in A:
                    continue
                B = frozenset(tuple((v+k*w) % q for v,w in zip(y,x))
                              for k in range(q) for y in A)
                if B not in spans:
                    spans.add(B)
                    todo.append(B)
        div = [a for a in range(1, q+1) if not q % a]
        for A in spans:
            orders = [tuple(order(x,q) for x in y) for y in A]
            for b in product(div, repeat=3):
                count += 1
                if len(A) != prod(b):
                    continue
                if any(t[i]*t[j] > b[i]*b[j] for t in orders
                       for i in range(3) for j in range(i)):
                    continue
                assert b in orders
                assert all(x <= z for t in orders for x,z in zip(t,b))
                assert len(A) == prod(max(t[i] for t in orders) for i in range(3))
                exact += 1
    # In degree four, even but nonzero M does not permit a
    # stabilizer correction by the multiplier five.
    assert 5*2 % 16 != 2 and 9*2 % 16 == 2 and 3**2 % 16 == 9
    return count, exact


if __name__ == "__main__":
    print("binary subgroup comparisons and equalities", two_power_checks())
    print("ordered orbit types and full-order sizes", orbit_checks())
    print("crossed character exponents and wrong-sign detections", cross_checks())
    print("seam phases and wrong-sign detections", seam_checks())
    print("support bounds", digit_checks())
    print("order-product comparisons", geometry_checks())

