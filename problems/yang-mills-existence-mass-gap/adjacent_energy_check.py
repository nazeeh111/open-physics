#!/usr/bin/env python3
"""Three readings, signed finite transfer, graph moments and phase preparation.

These are exact finite diagnostics. They do not use a fitted energy or imply
a gap for Yang--Mills theory.
"""
from fractions import Fraction as Q
from itertools import product


def coin():
    tests = failures = 0
    for n in (3, 5, 13):
        for i, j in product(range(n+1), repeat=2):
            x, y = 2*Q(i, n)-1, 2*Q(j, n)-1
            observed = sum((a < i) != (b < j)
                           for a, b in product(range(n), repeat=2))
            assert Q(observed, n*n) == (1-x*y)/2
            shared = Q(abs(i-j), n)
            failures += int(shared != Q(observed, n*n))
            tests += 1
    assert failures > 0
    # Actual conditional CDF for independent tilted coordinates on [-1,1].
    # p(x)=(1+t*x)/2. Check interval probabilities against its primitive
    # without assuming the probability integral transformation.
    cdf_tests = 0
    for t in (Q(0), Q(1, 3), Q(-1, 2), Q(9, 10)):
        F = lambda x: (x+1)/2+t*(x*x-1)/4
        assert F(Q(-1)) == 0 and F(Q(1)) == 1
        for i in range(17):
            a, b = Q(2*i-17, 17), Q(2*i-15, 17)
            assert F(b)-F(a) == (b-a)*(1+t*(a+b)/2)/2 > 0
            cdf_tests += 1
    print("independent coin pairs, shared failures, CDF intervals", tests, failures, cdf_tests)


def recover(p, K, h):
    u, v, w = p
    return K*K*(1-2*u), 2*K*K*(v-u)/h, 2*K*K*(2*v-w-u)/(h*h)


def cycle():
    # Power of the symmetric two-state transfer with sign eigenvalue z.
    # The trace contains both the forward and the backward energy difference.
    tests = negative = sharp = 0
    for n in (12, 18, 24):
        for z in (Q(1, 2), Q(4, 5), Q(9, 10)):
            for r in range(1, n//2-1):
                for h in (Q(1, 5), Q(1, 9)):
                    K = h**-2
                    pairs = [(z**(2*r)/(1+z**n), z),
                             (z**(n-2*r)/(1+z**n), 1/z)]
                    def entry(a, b, k):
                        return (1+a*b*z**k)/2
                    p = []
                    for k in range(3):
                        j = 2*r+k
                        d = sum(entry(a, b, j)*entry(b, a, n-j)*(1-a*b/K**2)/2
                                for a, b in product((-1, 1), repeat=2))
                        p.append(d/(1+z**n))
                    mm, aa, bb = recover(p, K, h)
                    assert (mm, aa, bb) == tuple(sum(w*((1-x)/h)**j for w, x in pairs)
                                                 for j in range(3))
                    assert bb >= 0
                    negative += aa < 0
                    for g in (Q(1, 5), Q(5, 3), Q(7)):
                        x = 2*K*K*((p[2]-p[1])-(1-g*h)*(p[1]-p[0]))/h**2
                        assert x == g*aa-bb
                        tests += 1
                    # The errors in M, A and B can all reach the claimed sizes.
                    err = Q(1, 10**12)
                    noise = (-err, err, -err)
                    m, a, b = recover([u+v for u, v in zip(p, noise, strict=True)], K, h)
                    assert (m-mm, a-aa, b-bb) == (2*K*K*err, 4*K*K*err/h, 8*K*K*err/h**2)
                    sharp += 1
    assert negative
    print("signed circumference tests, negative first moments, sharp error triples",
          tests, negative, sharp)


def precision():
    # h=log(1+1/N). The three exponential readings are rational.
    for n in (8, 64, 512, 4096):
        r = Q(n, n+1)
        for j in (0, 1, 2):
            a, b = r**(2*j), (r**j+r**(3*j))/2
            assert b-a == r**j*(1-r**j)**2/2
            assert 0 <= b-a <= 2*Q(1, n+1)**2
    assert 4-Q(9, 4)*2 < 0 < 5-Q(9, 4)*2
    print("indistinguishable to first order, opposite signs", 12)


def graph():
    # H=diag(0,1/16,2), inaccessible decomposition when testing only
    # the two vectors v+ and v- and not their linear combinations.
    H = (Q(0), Q(1, 16), Q(2))
    def forms(v):
        return tuple(sum((a.real*a.real+a.imag*a.imag)*x**j
                         for a, x in zip(v, H, strict=True))
                     for j in range(3))
    ratios = []
    for p, q in product(range(-3, 4), repeat=2):
        v = (Q(p), Q(p+q), Q(p-q))
        _, a, b = forms(v)
        if a:
            ratios.append(b/a)
            if (not p) != (not q):
                assert b/a > 1
    assert min(ratios) == H[1]
    # Even an arbitrarily good finite set of positive ratios can hide a tail.
    for n in range(1, 28):
        assert min(Q(1, j) for j in range(1, n+1)) == Q(1, n)
    print("positive ratios, least, decaying finite minimum", len(ratios), min(ratios), 27)


def sampling():
    def index(n):
        return (n & -n).bit_length()
    # Each fixed label is exact after a finite startup specific to that label.
    # An index drifting to infinity can carry a unit startup error indefinitely.
    for k in range(2, 10):
        lo = (2*k+2)*2**k
        ii = list(range(lo, lo+2**k))
        assert {index(n) for n in ii} >= set(range(1, k+1))
        assert all(n >= 2**index(n) for n in ii if index(n) <= k)
        r = lambda n: int(n < 2**index(n))
        assert max(Q(r(n), 2**index(n)) for n in ii) <= Q(1, 2**k)
        assert r(2**k) == 1
    print("cofinal schedules with drifting unweighted errors", 8)


def phase():
    # Each point has one positive violation. The signs (1,-1/4) and
    # (-1/4,1) can arise from g=3 and a scaled energy 1 or 4, respectively.
    # No common preparation can make both expectations nonpositive.
    hypotheses = [(Q(1), Q(-1, 4)), (Q(-1, 4), Q(1))]
    tests = 0
    for t in range(65):
        a = Q(t, 64)
        x, y = [a*l+(1-a)*r for l, r in hypotheses]
        assert (x+y)/2 == Q(3, 8)
        assert max(x, y) >= Q(3, 8)
        tests += 1
    assert all(min(row) < 0 for row in hypotheses)
    # Without the witness a vacuum-only component would pass.
    assert max((0, 0, 0)) == 0 and max((Q(1, 2)-0, 0, 0)) > 0
    # A sequence of low mean energies can stay entirely orthogonal to
    # the vacuum. For each fixed input spectral line the resolvent converges.
    checks = 0
    for E, L, u, v in product((Q(0), Q(1, 1000), Q(3)),
                              (Q(1), Q(10), Q(10**6)), range(-2, 3), range(-2, 3)):
        z = u/(1+L*E)
        value = (v-u)**2+L*E*v*v
        best = (z-u)**2+L*E*z*z
        assert value-best == (1+L*E)*(v-z)**2 >= 0
        checks += 1
    for L in (2, 8, 32, 128):
        E = Q(1, L**2)
        assert 1/(1+L*E) > Q(1, 2)
        assert 1/(1+L) < Q(1, 2)
    print("common preparation obstruction, exact minimizers, lack of uniform projection",
          tests, checks, 4)


def angular():
    # Work in the exact Laurent basis for rotations
    # in a spatial two-plane. Common radial packets have momenta 1/3, 1/2
    # or 2/3. Isolate the first two with one energy polynomial.
    # A dictionary maps (energy, spatial radius, angular weight) to an
    # amplitude in L2 of the circle.
    radii = (Q(1, 3), Q(1, 2), Q(2, 3))
    def packet(i, phase):
        return {(Q(E), r, m): Q(((m+2)*i+E+phase) % 7 - 3, 5)
                if E == 4 or (phase+i) % 3 == 1 else Q(0)
                for E, r, m in product((1, 2, 4), radii, range(-2, 3))}
    def add(packet_list):
        result = {}
        for v in packet_list:
            for key, c in v.items():
                result[key] = result.get(key, Q(0))+c
        return result
    def shift(v, k):
        return {(E, r, m+k): a*(4-E)*r**k for (E, r, m), a in v.items()}
    def energy(v, j):
        return sum(c*c*k[0]**j for k, c in v.items())
    overlaps = 0
    for phase_index in range(12):
        raw = [packet(i, phase_index) for i in range(7)]
        tested = [shift(v, i*5) for i, v in enumerate(raw)]
        combined = add(tested)
        for j in range(3):
            assert energy(combined, j) == sum(energy(v, j) for v in tested)
        assert 0 < energy(combined, 2) <= 2*energy(combined, 1)
        wrong = [shift(v, i) for i, v in enumerate(raw)]
        overlaps += int(energy(add(wrong), 2) != sum(energy(v, 2) for v in wrong))
    assert overlaps > 0
    # Constant sections on a two-dimensional excited space. At the
    # projection onto each given trial its quotient is four, and on
    # an orthogonal trial at the same character the quotient is one.
    cases = 0
    for x, y in product(range(-4, 5), repeat=2):
        n = x*x+y*y
        if n == 0:
            continue
        def ray(u, v):
            c = 3*Q(x*u+y*v, n)
            a, b = u+c*x, v+c*y
            return (a*a+b*b)/(u*a+v*b)
        assert ray(x, y) == 4 and ray(-y, x) == 1
        cases += 1
    print("angular forms, overlap failures, constant-section obstructions", 36, overlaps, cases)


if __name__ == "__main__":
    coin()
    cycle()
    precision()
    graph()
    sampling()
    phase()
    angular()
