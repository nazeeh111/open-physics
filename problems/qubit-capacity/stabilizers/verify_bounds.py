"""Certify the finite inequalities in main.tex using rational arithmetic.

Run with python3 -I -B verify_bounds.py. Floating point is used only for display.
"""

from fractions import Fraction as Q
from math import comb


def require(ok, description):
    if not ok:
        raise ArithmeticError(description)


def ln2_bounds(n):
    """Use the positive series for twice atanh(1/3)."""
    lo = 2 * sum(Q(1, (2*j + 1) * 3**(2*j + 1)) for j in range(n))
    hi = lo + Q(2, (2*n + 1) * 3**(2*n + 1)) * Q(9, 8)
    return lo, hi


def phi_bounds(x, n=32):
    """Enclose 1 minus the entropy of a binary variable of bias x."""
    require(-1 < x < 1, "entropy series argument")
    log_lo, log_hi = ln2_bounds(n)
    s = sum(x**(2*j) / (2*j * (2*j-1)) for j in range(1, n + 1))
    tail = x**(2*n+2) / ((2*n+2) * (2*n+1) * (1-x*x))
    return s / log_hi, (s + tail) / log_lo


def check_pairs():
    t = Q(351, 500)
    p, r = (1-t)/2, (1+t)/2
    u = t/r
    require(1-phi_bounds(t)[1] > r*u*u, "rank-one removal")
    for m, bound_a, bound_sum in ((2, 336, 998), (3, 195, 989)):
        w = p**m + r**m
        eps, theta, beta = p**m/w, r**m/w, u**m
        A = 1 - 4*eps*theta*(1-beta**2*theta)/(1-beta**2*theta**2)
        a = w*theta*beta**2
        b = w*A + ((1-w)*t*t if m == 3 else 0)
        require(a < Q(bound_a, 1000), f"a_{m}")
        require(a+b < Q(bound_sum, 1000), f"a_{m} + b_{m}")
        print(f"Block {m}     a = {float(a):.9f}    a + b = {float(a+b):.9f}")


def repetition_residual(m, a, b, p):
    """Equation (8) grouped by counts of positive and negative signs."""
    value = Q(0)
    for j in range(m + 1):
        for k in range(m - j + 1):
            w0, w1 = a**j * b**k, b**j * a**k
            factor = comb(m, j) * comb(m-j, k) * p**(m-j-k)
            value += factor * 2*w0*w1/(w0+w1)
    return value


def counts(m, first, later):
    """Law of the success count when the first success changes the rate."""
    dist = [Q(1)]
    for _ in range(m):
        nxt = [Q(0)] * (len(dist)+1)
        for j, mass in enumerate(dist):
            rate = later if j else first
            nxt[j] += mass*(1-rate)
            nxt[j+1] += mass*rate
        dist = nxt
    require(sum(dist) == 1, "normalized count distribution")
    return dist


def hinge_mean(dist, s):
    return sum(mass*max(0, s-max(1, j)) for j, mass in enumerate(dist))


def check_css():
    t = Q(169, 250)
    p, r = (1-t)/2, (1+t)/2
    u = t/r
    eta = r*u*u
    qstar, c, d = Q(546, 1000), Q(361, 1000), Q(434, 1000)
    require(eta < qstar and c < d < 1-qstar, "CSS reveal rates")
    phi_lo, phi_hi = phi_bounds(t)
    sq_lo, sq_hi = phi_bounds(t*t)
    require(phi_hi < c and t**4 < sq_lo/phi_hi < sq_hi/phi_lo < d,
            "hidden-bit posterior comparison")
    print(f"CSS         eta = {float(eta):.9f}   d0 < {float(sq_hi/phi_lo):.9f} (rounded)")

    a, b = (r+t)/2, (r-t)/2
    # The first three upper bounds are for r^m phi(u^m), the others for eta^m.
    lowers = (4546, 2696, 1554, 944, 573, 354, 219)
    uppers = (4540, 2331, 1231, 885, 483, 263, 144)
    for m, (lower, upper) in enumerate(zip(lowers, uppers), 1):
        e = repetition_residual(m, a, b, p)
        rhs = r**m*phi_bounds(u**m)[1] if m <= 3 else eta**m
        require(rhs < Q(upper, 10000) < Q(lower, 10000) < e, f"repetition m={m}")
        print(f"Repeat {m}    e = {float(e):.9f}    comparison = {float(rhs):.9f}")

    for m, ceilings in ((3, (870, 924)), (4, (795, 860, 910))):
        L = counts(m, 1-qstar, 1-qstar)
        R = counts(m, d, c)
        ratios = []
        for s, ceiling in enumerate(ceilings, 2):
            ratio = hinge_mean(L, s) / hinge_mean(R, s)
            require(ratio < Q(ceiling, 1000), f"count m={m}, s={s}")
            ratios.append(f"{float(ratio):.9f}")
        print(f"Count {m}    ", *ratios)
    for m, ceiling in ((3, 75), (4, 48), (5, 31)):
        require(1-u**(2*m) > (1-2*Q(ceiling, 1000))**2, f"flag m={m}")
    B = 1-d
    require(qstar/B * (1+(B-qstar)*B**3) < Q(969, 1000), "count m >= 5")

    # The two inequalities involving square roots in the weight criterion.
    require(1-u*u > Q(59, 100)**2, "tilted-walk lower bound")
    require(4*a*b > (eta*Q(6, 5)-p)**2, "eta / gamma")


def entropy_from_square(y):
    """Return rigorous bounds for h_2((1+sqrt(y))/2).

    Fixed-denominator integer arithmetic rounds each term outwards. This
    keeps the integers small even when y is close to one.
    """
    require(0 <= y < 1, "hybrid entropy argument")
    scale, n = 10**18, 1024
    a, b = y.numerator, y.denominator
    lo = hi = scale
    sum_lo = sum_hi = 0
    for j in range(1, n + 1):
        lo = lo*a // b
        hi = (hi*a + b - 1) // b
        den = 2*j * (2*j-1)
        sum_lo += lo // den
        sum_hi += (hi + den - 1) // den
    tail = Q(hi, scale)*y / ((2*n+2)*(2*n+1)*(1-y))
    log_lo, log_hi = ln2_bounds(24)
    return 1-(Q(sum_hi, scale)+tail)/log_lo, 1-Q(sum_lo, scale)/log_hi


def add(*intervals):
    return tuple(sum(endpoints) for endpoints in zip(*intervals))


def multiply(factor, interval):
    return tuple(sorted(factor*x for x in interval))


def check_hybrid():
    t = Q(10127, 15000)
    p, r = (1-t)/2, (1+t)/2
    u = t/r
    c = u*u

    def mixture(overlap, bias):
        return entropy_from_square(overlap**2 + (1-overlap**2)*bias**2)

    def W(x):
        return add(multiply(p, mixture(c, x)),
                   multiply(r, entropy_from_square((u*x)**2)),
                   *(multiply(r*(1+s*u*x)/2, mixture(c, (x+s*u)/(1+s*u*x)))
                     for s in (-1, 1)))

    def D(x):
        return add(multiply(p, entropy_from_square(x*x)), multiply(r, mixture(c*u, x)))

    lo, hi = multiply(r**3, add(W(0), multiply(-1, W(u)), multiply(-1, D(0)), D(u)))
    require(Q(596055397, 10**12) < lo <= hi < Q(596055399, 10**12),
            "four-site information difference")
    print(f"Hybrid      WDDW minus DDDW = {float(lo):.14f} bits (rounded)")


if __name__ == "__main__":
    check_pairs()
    check_css()
    check_hybrid()
    print("All rational bounds verified.")
