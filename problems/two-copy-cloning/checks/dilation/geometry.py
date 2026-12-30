"""Exact two-coordinate hull test and the sharp uniform error tradeoff."""

from fractions import Fraction as Q


def inside(p, q, cut):
    """Is (p,q) in the signed rotation hull? The two inputs are rational pairs."""
    a, b = p
    c, d = q
    u = 1 - a * a - b * b
    v = 1 - c * c - d * d
    if u < 0 or v < 0:
        return False
    # Write m for the midpoint of the excluded angular interval.
    # Compare sin(m)*y with cos(m)*x + sqrt(r), without a floating-point square root.
    x = 1 - abs(a * c + b * d)
    y = abs(a * d - b * c)
    r = u * v
    t = (1 + cut) * Q(1, 2)  # cos(2m)^2
    A = y * y - x * x - 2 * r
    B = y * y + x * x
    if A <= 0 or A * A <= B * B * t:
        return True
    # A-B sqrt(t) > 0. Only now square one more time.
    L = A * A + B * B * t - 8 * x * x * r
    R = 2 * A * B + 8 * x * x * r
    return L <= 0 or L * L <= R * R * t


def passes(endpoint, mixed, cut):
    """Compare arccos(1-endpoint)+arccos(1-mixed) to half the gap."""
    u, v = 1 - endpoint, 1 - mixed
    a = u * v
    b = (1 - u * u) * (1 - v * v)
    t = (1 + cut) * Q(1, 2)
    # Need a-sqrt(b) <= sqrt((1+sqrt(t))/2).
    if a * a <= b:
        return True
    s = 2 * (a * a + b) - 1
    if s <= 0:
        return True
    w = s * s - 16 * a * a * b - t
    return w <= 0 or w * w <= 64 * a * a * b * t


def bracket(test, digits=12):
    """First point of an increasing closed condition in [0,1]."""
    d = 10**digits
    if test(Q(0)):
        return 0, 0
    lo, hi = 0, d
    while hi - lo > 1:
        m = (lo + hi) // 2
        if test(Q(m, d)):
            hi = m
        else:
            lo = m
    return lo, hi


def decimal(k, digits):
    a, b = divmod(k, 10**digits)
    return f"{a}.{b:0{digits}d}"


def frontier(cut, epsilon=None):
    return bracket(lambda v: passes(epsilon if epsilon is not None else v, v, cut))


def report(cut, epsilon, trial):
    lo, hi = frontier(cut, epsilon)
    print(
        "Uniform guarantee assuming commuting original readouts and input dimension at least two."
    )
    what = (
        "Smallest common budget"
        if epsilon is None
        else f"Smallest mixed budget with endpoint budget {epsilon}"
    )
    if hi == 0:
        print(f"{what} = 0")
    else:
        print(f"{what} lies in ({decimal(lo, 12)}, {decimal(hi, 12)}].")
    if trial is not None:
        ok = passes(epsilon if epsilon is not None else trial, trial, cut)
        print("SUFFICIENT" if ok else "INSUFFICIENT", f"— tested {trial} exactly.")
