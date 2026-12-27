"""Rational instances and analytic bias limits used in the manuscript."""
from math import factorial
from poly import Q, T, add, mul, power, scale, to_cheb, trim, from_cheb


def witness(k, q, m):
    """Response peaking at +1. The two root types are −1 and 1/m."""
    r, D = k//2, k*q
    t = Q(m+1, m-1)
    critical = Q((m+1)*r, 2*m*D)**r * (t*Q(D-r, D))**(D-r)
    if critical > 1:
        raise ValueError("chosen endpoint is not justified by the witness test")
    return mul(power([Q(1, 2)]*2, 2*r), power([Q(-1, m-1), Q(m, m-1)], 2*(D-r)))


def entropy(d):
    # -x log x ≈ H_(d+1) x/2 − x³ R(x), d even.
    out, harmonic = [0], Q(0)
    for i in range(d+1, 0, -1):
        harmonic += Q(1, 2*i)
        out = add(mul(out, [1, 0, -1]), [harmonic])
    return out


def entropy_bias(d, gap):
    """Trace bias if all nonzero eigenvalues are at least gap."""
    return (1-gap**2)**(d+2)/(2*(d+2)*gap**2)


def thermal(d, t):
    # Purity-weighted exp(−t(1−x)), t a positive integer.
    p = [0]
    for j in range(2*d, -1, -1):
        p = add(mul(p, [-t, t]), [Q(1, factorial(j))])
    return p


def complex_filter(d):
    # Squared response of two orthogonal quadratures.
    a = add(scale(T(d), Q(3, 5)), scale(T(d-2), Q(-1, 4)))
    b = add(scale(T(d-1), Q(1, 2)), [Q(1, 50)])
    return add(power(a, 2), power(b, 2))


def cases():
    all_modes = ("exact", "carrier", "mesh", "effects", "squares")
    simple = ("exact", "effects", "squares", "appendix")
    full = all_modes+("appendix",)
    examples = {}
    def add_case(name, k, q, p, modes, opt=False, bias=Q(0)):
        raw = dict(k=k, q=q, basis="chebyshev", coefficients=to_cheb(p), error="1/100")
        examples[name] = (raw, modes, opt, bias)
    # Endpoint witnesses, small and growing. The same degree-16 target with
    # three caps separates extra capacity from actual approximation.
    for k, q, m in [(2, 4, 5), (4, 8, 11), (6, 8, 11), (2, 32, 31)]:
        add_case(f"edge-{k}-{q}", k, q, witness(k, q, m), all_modes, k*q <= 10)
    for q in (5, 7):
        add_case(f"slack-2-{q}", 2, q, witness(2, 4, 5), ("exact", "effects"), True)
    for k, q in [(2, 4), (3, 2), (4, 4), (8, 1), (8, 4)]:
        add_case(f"wave-{k}-{q}", k, q, power(T(k*q), 2), full if k*q <= 8 else simple,
                 k*q <= 8)
    # An identical oscillatory target at different widths and caps.
    for k, q in [(2, 12), (4, 6), (6, 4), (8, 3), (8, 6), (16, 6)]:
        add_case(f"width-{k}-{q}", k, q, power(T(24), 2),
                 ("exact", "effects", "appendix") if k <= 8 else ("effects",))
    for k, q in [(2, 4), (3, 3), (4, 6)]:
        add_case(f"complex-{k}-{q}", k, q, complex_filter(k*q), all_modes, k*q <= 9)
    for q in [2, 8, 16]:
        d = 3*q
        add_case(f"entropy-3-{q}", 3, q, entropy(d), full if q != 16 else simple,
                 d <= 9, entropy_bias(d, Q(1, 3)))
    for q, t in [(4, 2), (10, 6)]:
        add_case(f"thermal-2-{q}", 2, q, thermal(2*q, t), all_modes, q == 4,
                 Q(t**(4*q+1), factorial(4*q+1)))
    add_case("power", 4, 3, [0]*24+[1], simple)
    return examples

