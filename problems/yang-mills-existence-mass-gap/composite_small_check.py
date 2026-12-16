"""Finite integer-function and orbit controls for the cyclic lifting argument."""
from itertools import product
from math import gcd, lcm, prod
from fractions import Fraction as Q


def binary_mixed():
    signed = positive = 0
    for dims in ((2, 2), (2, 3), (3, 2), (2, 2, 2)):
        points = list(product(*(range(p) for p in dims)))
        n = len(points)
        weights = [prod(p//gcd(p, b) for p,b in zip(dims, y)) for y in points]
        table = []
        mod = lcm(*dims)
        for y in points:
            row = [sum(a*b*(mod//p) for a,b,p in zip(x,y,dims))%mod for x in points]
            assert mod in (2, 6)
            if mod == 2:
                row = [3*v for v in row]
            cos2 = [2, 1, -1, -2, -1, 1]
            sine = [0, 1, 1, 0, -1, -1]
            table.append(([cos2[i] for i in row], [sine[i] for i in row]))
        bound = 3 if 3 in dims else 2
        for f in product(range(-bound, bound+1), repeat=n):
            mass = sum(abs(z) for z in f)
            if not mass or mass >= 3*n//2:
                continue
            nz = [(a,z) for a,z in enumerate(f) if z]
            maxweight = 1
            pd = min(f) >= 0
            for w,(cos2,sine) in zip(weights, table):
                re = sum(z*cos2[a] for a,z in nz)
                im = sum(z*sine[a] for a,z in nz)
                if re or im:
                    maxweight = max(maxweight, w)
                if pd and (re<0 or im):
                    pd = False
            if (3*mass*maxweight<4*n if 3 in dims else 2*mass*maxweight<3*n):
                assert max(abs(z) for z in f) <= 1
                signed += 1
            if pd and 2*mass*maxweight<3*n:
                assert f[0]==1 and max(f)==1
                positive += 1
    return signed, positive


def orbits():
    tests = full = half = 0
    for q in range(2, 21):
        units = [a for a in range(q*q) if gcd(a,q)==1]
        squares = {a*a%(q*q) for a in units}
        ds = [b for b in range(1, q+1) if q%b==0]
        for triple in product(ds, repeat=3):
            congruent = list(product(*(range(d) for d in triple)))
            # For an increment, product modulo q^2 is 1+q sum(a_i).
            projected = {r for r in congruent
                         if any(1+q*((sum(r)+k*gcd(*triple))%q) in squares
                                for k in range(q//gcd(*triple)))}
            expect_half = (q%2==0 and q%8!=0 and all(d%2==0 for d in triple))
            assert len(projected)*(1+expect_half)==prod(triple)
            if expect_half:
                half += 1
                assert (1, 0, 0) not in projected
            else:
                full += 1
            tests += 1
    return tests, full, half


def threshold():
    samples = [Q(p, q) for p in range(1, 10) for q in range(1, 10)
               if 2*p >= q and p<=2*q]
    count = endpoint = 0
    for x,y,z in product(samples, repeat=3):
        p = x*y*z
        b = max(x*y, x*z, y*z)
        if p*3 >= 2 and b <= 1:
            assert 9*b**3 > 4
            count += 1
            endpoint += int(p*3==2)
    assert endpoint > 0
    return count, endpoint


if __name__ == "__main__":
    print("Small signed and positive functions", binary_mixed())
    print("Orbits, full and half", orbits())
    print("Strict pair inequalities and exact endpoints", threshold())
