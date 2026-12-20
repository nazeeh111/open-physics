"""Independent controls for the mathematical review of the binary stress test.

Run with python3 -B work/ym20/binary_stress_audit.py. The first two checks
are exact. The SU(2) quadrature and periodic Gaussian calculation use double
precision. None establishes continuum convergence or a Yang–Mills gap.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, cos, exp, factorial, fsum, pi, prod, sin


def gapless():
    # z = exp(-E), with weight 1 at 1/4 and weights 2^-j at 1-2^(-j-1).
    # Sum the infinite geometric series exactly after binomial expansion.
    def moment(k):
        return F(1, 4)**k + sum(comb(k, r)*F(-1, 2)**r/(2**(r+1)-1)
                                for r in range(k+1))

    def form(d, k=0):
        q = F(1, 2)**d
        return q*moment(k) - (1+q)*moment(k+d) + moment(k+2*d)

    assert moment(0) == 2
    assert form(1) == F(47, 336) and form(2) > 0
    assert form(3) == F(-25149077, 564408320)
    cancelled = form(1, 2) - form(1, 1)/2 + form(1)/16
    assert cancelled == F(-109, 7440)
    assert form(1) - F(3, 16) == -F(1, 21)
    print(f"Gapless Q form at d=1, d=3, and after cancellation at d=1: "
          f"{form(1)}, {form(3)}, {cancelled}")


def signed_transfer():
    # h=1/9, rho=2h, t=20h. A strip starts at 18h and has width 3h.
    # Physical period 8. Compare matrix multiplication with the spectral sum.
    states = range(3)

    def matrix(f):
        return [[f(i, j) for j in states] for i in states]

    def mul(a, b):
        return matrix(lambda i, j: sum(a[i][k]*b[k][j] for k in states))

    def transpose(a):
        return matrix(lambda i, j: a[j][i])

    basis = [[1, 2, 2], [2, -2, 1], [2, 1, -2]]
    lam = (117, 36, 9)
    t = [[33, 12, 30], [12, 69, 42], [30, 42, 60]]
    assert mul(t, basis) == matrix(lambda i, j: basis[i][j]*lam[j])
    assert mul(transpose(basis), basis) == matrix(lambda i, j: 9*(i == j))
    powers = [matrix(lambda i, j: int(i == j))]
    for _ in range(44):
        powers.append(mul(powers[-1], t))

    def insert(mark):
        inner = matrix(lambda i, j: t[i][j]*mark(i, j))
        return mul(mul(t, inner), t)

    # Multiply in chronological order from the zero seam. The shifts move
    # different strips, so equality on moving a shift can be checked.
    def pairing(a, b, left=0, right=0):
        start = 18 + right
        reflected = 72 - 18 - 3 - left
        kernel = powers[start]
        for block in (b, powers[reflected-start-3], transpose(a),
                      powers[72-reflected-3]):
            kernel = mul(kernel, block)
        return sum(kernel[k][k] for k in states)

    x = insert(lambda i, j: 3*i*i - 5*j + 2*i*j - 7)
    sign = insert(lambda i, j: 1 if i < j else -1)
    c = F(pairing(sign, x), pairing(sign, sign))
    residual = matrix(lambda i, j: x[i][j] - c*sign[i][j])
    assert c and pairing(sign, residual) == 0
    d = mul(mul(transpose(basis), x), basis)
    atoms = [(F(lam[i], lam[j]), F(d[i][j], 9)**2 * lam[i]**36 * lam[j]**30)
             for i, j in product(states, repeat=2)]
    assert all(weight > 0 for _, weight in atoms)
    for n in range(-8, 9):
        raw = pairing(x, x, right=n)
        assert raw == sum(weight * z**n for z, weight in atoms)
        if n:
            assert raw != sum(weight * z**(-n) for z, weight in atoms)
        delta = raw - c*c*pairing(sign, sign, right=n)
        assert delta == (pairing(residual, x, right=n)
                         + c*pairing(sign, residual, left=n))
        if n:
            assert delta != (pairing(residual, x, right=n)
                             + c*pairing(sign, residual, left=-n))
    assert (pairing(residual, residual, left=4, right=4)
            == pairing(residual, residual, right=8) > pairing(residual, residual))
    print("Signed transfer and shift of residual: 17 lags, 16 reversed-sign "
          "failures, forward thermal norm growth")


def conditional_haar():
    # SU(2), beta=1/2, measured staple I. The other five staples can
    # all be I or all be -I, giving tilted Haar exponents 3 and -2.
    def mass(kappa, theta, steps):
        width = (pi-theta) / steps
        def term(i):
            angle = theta + i*width
            return sin(angle)**2 * exp(kappa*cos(angle))
        return width/3 * (term(0)+term(steps)+fsum(
            (4 if i % 2 else 2)*term(i) for i in range(1, steps)))

    def mean(kappa, target, used):
        lo, hi = 0.0, pi
        cutoff = (1+target)/2 * mass(used, 0, 512)
        for _ in range(46):
            mid = (lo+hi)/2
            if mass(used, mid, 512) > cutoff:
                lo = mid
            else:
                hi = mid
        return 2*mass(kappa, mid, 2048)/mass(kappa, 0, 2048) - 1

    target = -2/15
    correct = mean(3, -1/3, 3) * mean(-2, 2/5, -2)
    wrong = mean(3, -1/3, 0) * mean(-2, 2/5, 0)
    assert abs(correct-target) < 1e-8 and abs(wrong-target) > 0.1
    print(f"SU(2) sign product: {correct:.9f}, untilted ranks: {wrong:.9f}")


def clover_cross(radius):
    # Physical-shell first comparison, one color. Work in lattice steps.
    # Sum over signed frequency permutations of a finite periodic 4D grid.
    side = 4*radius + 2
    half = side//2
    cap = 3*radius//2
    def signs(j):
        return 1 if j in (0, half) else 2
    cosines = [[cos(2*pi*k*j/side)*signs(j) for j in range(cap+1)]
               for k in range(half+1)]

    @lru_cache(None)
    def fourier(k, r2=0):
        # Radial smooth plateau through 1.05 R, vanishing from 1.45 R.
        if 400*r2 >= 841*radius**2:
            return 0.0
        if not k:
            if 400*r2 <= 441*radius**2:
                return 1.0
            u = (400*r2 - 441*radius**2)/(400*radius**2)
            v = exp(-1/(1-u))
            return v/(v+exp(-1/u))
        return fsum(cosines[k[0]][j]*fourier(k[1:], r2+j*j)
                    for j in range(cap+1))

    raw, clover, unoriented = [], [], []
    for k in combinations_with_replacement(range(half+1), 4):
        if not k[-1]:
            continue
        ways = 24 // prod(factorial(m) for m in Counter(k).values())
        weight = ways*prod(signs(j) for j in k)*fourier(k)/side**4
        lam = [2 - 2*cos(2*pi*j/side) for j in k]
        for a, b in combinations(lam, 2):
            # Diagonal of the curl projector. Average over six orientations.
            entry = weight*(a+b)/(6*sum(lam))
            raw.append(entry)
            clover.append(entry*(1-a/4)*(1-b/4))
            # Removing the orientation signs changes both averaging factors.
            unoriented.append(entry*(a/4)*(b/4))
    missing = fourier((0,)*4)/(2*side**4)
    assert abs(fsum(raw) + missing - 0.5) < 1e-12
    result = fsum(clover), fsum(unoriented), missing
    fourier.cache_clear()
    return result


def gaussian():
    errors = []
    for radius in (2, 4, 8):
        good, bad, missing = clover_cross(radius)
        errors.append(abs(good + missing - 0.5))
        print(f"R={radius} scaled cross covariance: {good:.9f}, "
              f"orientation removed: {bad:.9f}, missing zero mode: {missing:.9f}")
    assert errors[-1] < errors[0] and errors[-1] < 0.01
    assert abs(bad) < 0.001 and good > 0.45


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization so the checks execute.")
    gapless()
    signed_transfer()
    conditional_haar()
    gaussian()
