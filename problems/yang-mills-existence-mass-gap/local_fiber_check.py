"""Independent finite controls of local-fiber.tex, Python standard library only."""

import cmath
from fractions import Fraction as Q
from itertools import product
from math import cos, cosh, exp, pi, sin, sinh, sqrt


def check(statement, description):
    if not statement:
        raise ArithmeticError(description)


def transforms():
    """Complex Euclidean transformation versus a product of boosts."""
    count = 0
    for mass, p, angle in product((0, 0.02, 2),
                                  ((1, 2, 3), (-2, -1, 3), (1, -4, -1)),
                                  product((-0.21, 0, 0.12), repeat=3)):
        energy = sqrt(mass**2 + sum(v*v for v in p))
        t, x = 0.7, [-0.12, 0.03, 0.01]
        # R(θ)^−1 first applies R_1(θ_1)^−1.
        a, y = t, x[:]
        for i, rapidity in enumerate(angle):
            c, z = cmath.cos(1j*rapidity), cmath.sin(1j*rapidity)
            a, y[i] = c*a+z*y[i], c*y[i]-z*a
        # Apply the transposed factors on the dual variables in reverse.
        b, k = energy, list(p)
        for i in reversed(range(3)):
            c, z = cosh(angle[i]), sinh(angle[i])
            b, k[i] = c*b-z*k[i], c*k[i]-z*b
        lhs = -a*energy+1j*sum(i*j for i, j in zip(y, p))
        rhs = -t*b+1j*sum(i*j for i, j in zip(x, k))
        check(abs(lhs-rhs) < 1e-12, "inverse rotation or boost sign")
        check(b > 0 and abs(b*b-sum(v*v for v in k)-mass**2) < 1e-11,
              "mass preservation")
        count += 1
    print(f"PASS {count} rotation continuations and invariant squares")


def circle_coefficients():
    """Squared norms via double Fourier coefficients on finite mass shells."""
    n = 36
    frequencies = [2*pi*j/n for j in range(n)]
    p = (0.3, -0.4, 0.7)
    shells = [sqrt(sum(z*z for z in p)+m*m) for m in (0, 0.4, 0.7, 1.1)]
    vectors = [[exp(-e*(0.65+0.24*cos(t))) * cmath.exp(1j*0.3*sin(t))
                for e in shells] for t in frequencies]
    gram = [[sum(z.conjugate()*w for z, w in zip(a, b)) for b in vectors]
            for a in vectors]
    weights = []
    for k in range(11):
        f = [cmath.exp(-1j*k*t)/n for t in frequencies]
        c = [sum(f[j]*vectors[j][i] for j in range(n)) for i in range(len(shells))]
        squared = sum(abs(x)**2 for x in c)
        direct = sum(f[j].conjugate()*f[l]*gram[j][l]
                     for j, l in product(range(n), repeat=2))
        check(abs(direct-squared) < 1e-12, "polarized Fourier coefficient")
        weights.append(squared)
    check(weights[-1] < 1e-18*weights[0], "nontrivial analytic control")
    for r in range(1, 201):
        check(r**3*Q(1, r**4)+Q(1, r) == Q(2, r), "cutoff balance")
    print("PASS 11 vector Fourier identities and 200 exact cutoff balances")


def exact_grid():
    count = 0
    p = (0.4, -0.7, 1.2)
    for s, length in product(range(1, 8), (2**14, 2**19, 2**25)):
        width = length**(-1/8)
        mesh = 2*pi/length
        q_idx = [round(s*value/mesh) for value in p]
        for total in q_idx:
            first = [round(total/s+(j-(s-1)/2)*width/mesh) for j in range(s-1)]
            frequencies = first+[total-sum(first)]
            check(sum(frequencies) == total, "exact grid sum")
            for j in range(s):
                for k in range(j):
                    x = abs(frequencies[k]-frequencies[j])*mesh
                    check(x >= 0.9*width, "coordinate separation")
                    check(abs(1-cmath.exp(0.01j*x)) >= 0.008*width,
                          "shift multiplier")
                    count += 1
    print(f"PASS {count} switched-frequency scalar controls")


def delayed_low_weights():
    # Exact geometric heat factors. As the smallest weight decreases,
    # the time cost of making the below-threshold component visible grows.
    count = 0
    for slots in range(1, 6):
        last = -1
        for k in (5, 12, 24, 48, 72):
            heat = (Q(1, 4), Q(3, 4))
            probs = (Q(1)-Q(1, 2**k), Q(1, 2**k))

            def moment(delay, time):
                answer = Q(1)
                for j in range(slots):
                    answer *= sum(a*z**(2*delay+2*j+time)
                                  for a, z in zip(probs, heat))
                return answer

            target = Q(1, 2)**slots
            # The later slots already introduce heat. In this control
            # their shift alone exposes the k=5 tail when all five are used.
            visible = moment(0, 1) > target*moment(0, 0)
            check(visible == (slots == 5 and k == 5), "slot-delay visibility")
            delay = 0
            while moment(delay, 1) <= target*moment(delay, 0):
                delay += 1
                check(delay < 100, "undetected low tail")
            check(delay > last, "time cost did not increase")
            last = delay
            check(moment(delay, 1) <= heat[1]**slots*moment(delay, 0),
                  "upper heat bound")
            count += 1
    print(f"PASS {count} exact delayed detection tests")


def same_phase():
    # Each detector by itself permits a phase with nonpositive defect.
    # There is no such common phase. The infimum must use the same marker.
    defects = ((Q(3), Q(-1)), (Q(-1), Q(3)))
    check(all(min(row) < 0 for row in defects), "individual tests")
    check(min(sum(row[i] for row in defects) for i in (0, 1)) == 2,
          "common finite-list obstruction")
    count = 0
    for a, b in product(range(-5, 6), repeat=2):
        if a == b == 0:
            continue
        w = a*a, b*b
        average = sum(w[i]*sum(row[i] for row in defects)
                      for i in range(2))/sum(w)
        check(average == 2, "weighted common marker")
        count += 1
    print(f"PASS {count} common-marker tests and separate minima counterexample")


if __name__ == "__main__":
    transforms()
    circle_coefficients()
    exact_grid()
    delayed_low_weights()
    same_phase()
