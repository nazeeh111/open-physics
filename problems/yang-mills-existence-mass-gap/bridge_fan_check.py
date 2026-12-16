"""Independent arithmetic and incidence controls for the dyadic fans."""
from collections import Counter
from fractions import Fraction
from math import isqrt
from itertools import product


def color(h, radius):
    assignment = {}
    for x in range(h):
        omitted = {assignment[z] for d in range(1, radius + 1)
                   for z in ((x+d) % h, (x-d) % h) if z in assignment}
        assignment[x] = next(i for i in range(2*radius + 1) if i not in omitted)
    for x in range(h):
        for d in range(1, radius + 1):
            assert assignment[x] != assignment[(x+d) % h]
    return assignment


def fan(x, y, t, r, h):
    path = [(x, (y+i) % h, 1) for i in range(t)]
    path += [((x+i) % h, (y+t) % h, 0) for i in range(r)]
    path += [((x+r) % h, (y+i) % h, 1) for i in reversed(range(t))]
    assert len(path) == len(set(path)) == r + 2*t
    return path


def count_offset(u, r, q, period, corner):
    """A u-square is a dyadic descendant in the x,y plane of an r-square.
    For an r-square origin z, a test edge at x=z+[-r,r]^3 uses offsets
    congruent to z mod r, where z is lifted coherently with x.
    """
    total = 0
    wrong = 0
    for axis, a in enumerate(corner):
        shifts = range(0, r, u) if axis < 2 else [0]
        factor = 0
        mismatch = 0
        for shift, s in product(shifts, range(-r, r + 1)):
            x = (a - shift + s) % period
            z = x - s
            assert (z + shift - a) % period == 0
            offsets = [alpha for alpha in range(q) if (alpha-z) % r == 0]
            assert len(offsets) * r == q
            factor += len(offsets)
            mismatch += sum((alpha-(z % period)) % r != 0 for alpha in offsets)
        total = total * factor if axis else factor
        wrong += mismatch
    exact = Fraction(total, q**3)
    assert exact == Fraction(2*r+1, r)**3 * (r//u)**2
    assert exact <= 27 * (r//u)**2
    return wrong > 0


def main():
    paths = 0
    variances = 0
    shortcuts_rejected = 0
    for r in range(1, 9):
        h = 10*r + 3
        width = isqrt(r-1)+1
        cx = color(h, r)
        cy = color(h, width)
        ci = color(h, r+1)
        assert (max(cx.values())+1)*(max(cy.values())+1)*(max(ci.values())+1) <= 45*r*r*width
        used = set()
        for x, y in product(range(h), repeat=2):
            multi = Counter()
            for t in range(width):
                multi.update(fan(x, y, t, r, h))
                paths += 1
            cost = sum(v*v for v in multi.values())
            assert 3*cost == 3*r*width+(width-1)*width*(2*width-1)
            assert cost**2 <= 9*width**4*r
            shortcuts_rejected += cost > r*width
            variances += 1
            for e in multi.keys():
                key = cx[x], cy[y], e
                assert key not in used
                used.add(key)
    aliases = checks = 0
    for k in range(5):
        q = 2**k
        h = 15*q+1
        for i in range(k+1):
            for j in range(i, k+1):
                for corner in product((0, h-1, h//2), repeat=3):
                    aliases += count_offset(2**i, 2**j, q, h, corner)
                    checks += 1
    rates = 0
    for power in range(4, 70):
        q = 2**power
        for beta in (q**2, 2*q**2, 4*q**2-1):
            # m_1/D = beta^-3, tau_1/epsilon = 1.
            assert Fraction(beta, beta**3) == Fraction(1, beta**2)
            # For r >= 2 the selected-slice fraction is r/q.
            # The product m_r tau_r^2 / (D epsilon^2) is beta^-1 (r/q)^3.
            for i in range(1, power+1):
                r = 2**i
                weight = Fraction(r, q)
                rate = weight * beta * (weight**3/beta) / (r**4)
                assert rate == Fraction(1, q**4) >= Fraction(1, beta**2)
                assert (weight / r**2)**2 >= Fraction(1, beta**2)
                rates += 1
    assert aliases and shortcuts_rejected
    print(f'{paths} paths, {variances} fan costs, {shortcuts_rejected} shared-leg omissions caught')
    print(f'{checks} offset counts, {aliases} wrong-residue controls, {rates} rate comparisons')


if __name__ == '__main__':
    main()
