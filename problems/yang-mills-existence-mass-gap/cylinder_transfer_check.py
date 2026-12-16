"""Independent arithmetic for transfers, norm powers and pressure interpolations."""
from fractions import Fraction
from itertools import product
from math import exp, log, sqrt
from random import Random


def seam_tests():
    rng = Random(7264)
    examples = 0
    for p, m in product((4, 8, 12, 16, 20), (1, 2, 3, 6)):
        ell = p*m
        grid = 5
        for _ in range(5):
            r = rng.choice((3, 5, 7))
            finer = r*grid
            h = Fraction(ell, 2*grid)
            assert h*finer % 2 == 0
            pts = [j*h for j in range(2*grid)]
            assert len(pts) == len(set(pts))
            assert min(pts) >= 0 and max(pts) < ell
            assert all(t*grid % 1 == 0 for t in pts)
            for i in range(2*m):
                assert (i*p*finer//2+1) % r == 1
            # Time slab [-1,1] has n=P/2 alternating copies, with
            # two ordinary times and two reflected positions in each.
            n = p//2
            assert n % 2 == 0
            marks = [(2*j*grid+(-1)**j*d, x*p*grid//2)
                     for j in range(n) for d in (0, 1) for x in (0, 1)]
            assert len({(u % (p*grid), v % (p*grid)) for u,v in marks}) == 2*p
            examples += 1
            grid = finer
    return examples


def sums():
    cases = wrong = 0
    rng = Random(9205)
    for size in range(2, 16):
        for _ in range(12):
            # A sum of exponentials of four-volume has positive transfers
            # in every direction. The common bulk term cancels exactly.
            exponents = [0]+[rng.random()**2/200000 for i in range(size-1)]
            p = rng.choice([8, 12, 16, 20])
            u = rng.choice([1, 2, 3, 4])
            def pressure(t, x):
                v = t*x*p*p
                return log(sum(exp(-v*e) for e in exponents))/v
            ref = pressure(p, p)
            rhs = u/(p-u)*(pressure(u,p)-ref)
            assert ref <= rhs + 1e-14
            wrong += int(ref > u/p*(pressure(u,p)-ref) + 1e-14)
            # Positive heat trace, tail estimate and two-point tilt.
            energies = sorted([1000*e for e in exponents])
            t = 5.5
            s = 0.75
            threshold = energies[size//2]
            assert sum(exp(-2*s*e) for e in energies if e > threshold) <= (
                exp(-s*threshold)*sum(exp(-s*e) for e in energies))
            x = [[rng.randint(1, 40) for _ in energies] for _ in energies]
            a = [[x[i][j]+x[j][i] for j in range(size)] for i in range(size)]
            r = 1
            while r < max(energies)/2:
                r *= 3
            delta = 1/r
            def moment(z):
                return sum(exp(-t*e-z*(v-e))*a[i][j]**2
                           for i,e in enumerate(energies)
                           for j,v in enumerate(energies))
            tilted = moment(delta)
            band = sum((exp(-t*e)+exp(-t*v))*a[i][j]**2
                       for i,e in enumerate(energies)
                       for j,v in enumerate(energies) if abs(v-e) <= r)
            assert band <= 2*exp(1)*tilted + 1e-9
            assert abs(moment(t-delta)-tilted) < 1e-8
            assert moment(t/2) <= tilted+1e-8
            cases += 1
    assert wrong > 40
    return cases, wrong


def schatten():
    rng = Random(17203)
    tests = 0
    for p, dim in product((4, 8, 12, 16), range(1, 18)):
        n = p//2
        x = [rng.random() for _ in range(dim)]
        y = [rng.random() for _ in range(dim)]
        lhs = sum(a*b for a,b in zip(x,y))
        rhs = sum(y)*(sum(a**n for a in x))**(1/n)
        assert lhs <= rhs+1e-12
        assert rhs <= sum(y)*sqrt(sum(a*a for a in x))+1e-12
        tests += 1
    return tests


if __name__ == "__main__":
    print("Seam and mark configurations", seam_tests())
    print("Secant and response tests, incorrect losses", sums())
    print("Schatten tests", schatten())
