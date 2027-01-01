"""Thermal sensitivity of the ideal Ising fit to transverse calorimetry.

All temperatures in kelvin. The proof for a measured spin score does
not require an Ising Hamiltonian or even equilibrium.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, ceil

from .geometry import down, up, DATA
from .spectra import read_json
from .interval import coefficients, budget, support, weight
from .dimer_bounds import I

SOURCE = read_json(DATA/"ising.json")
GRID = 10**42
EXP_STEPS = 100


def _dyadic_cosines(n):
    """cos(j pi/n) on a power-of-two mesh by monotone half angles."""
    if n == 1:
        return ((GRID, GRID), (-GRID, -GRID))
    if n < 1 or n % 2:
        raise ValueError("use a power-of-two cosine grid")
    half = _dyadic_cosines(n//2)
    left = []
    for lo, hi in half:
        a = isqrt((GRID+lo)*GRID//2)
        b = min(GRID, 1+isqrt((GRID+hi)*GRID//2))
        left.append((a, b))
    left[-1] = (0, 0)
    return tuple(left+[(-b, -a) for a, b in left[-2::-1]])


@lru_cache(maxsize=16)
def mesh(low, high, n):
    """Increasing dispersion at fixed ratio. Return elementwise enclosures."""
    if not 0 < low <= high < 1:
        raise ValueError("use a paramagnetic reference")
    x = int(low*GRID)
    y = ceil(high*GRID)
    pairs = []
    for lower, upper in _dyadic_cosines(n):
        a = isqrt((GRID-y)**2+2*x*(GRID-upper))
        b = 1+isqrt((GRID-x)**2+2*y*(GRID-lower))
        pairs.append((a, b))
    return tuple(pairs)


def _exp_minus(x, high):
    # Bound exp(-x) on [0,1000] by taking 2^100 powers. Integer
    # rounding in 10^-42 units. For an even larger x use monotonicity.
    if x < 0:
        raise ValueError("negative exponential argument")
    if x >= 1000:
        return int(high)  # exp(1000)>2^1000>10^42
    step = 1 << EXP_STEPS
    a, b = x.numerator, x.denominator*step
    if high:
        p = (GRID*b+b+a-1)//(b+a)
        for _ in range(EXP_STEPS):
            p = (p*p+GRID-1)//GRID
    else:
        p = GRID*(b-a)//b
        for _ in range(EXP_STEPS):
            p = p*p//GRID
    return p


@lru_cache(maxsize=256)
def gap(low, high, gamma, t, n=256):
    """Enclose s0-s = average 2 e(k)/(1+exp(Gamma e(k)/T))."""
    if t < 0 or gamma <= 0:
        raise ValueError("expected nonnegative temperature and positive field energy")
    if t == 0:
        return Q(0), Q(0)
    cells = mesh(low, high, n)
    lower = upper = 0
    for j in range(n):
        a, b = cells[j][0], cells[j+1][1]
        p = _exp_minus(gamma*b/(t*GRID), False)
        q = _exp_minus(gamma*a/(t*GRID), True)
        lower += 2*a*p//(GRID+p)
        upper += (2*b*q+GRID+q-1)//(GRID+q)
    return Q(lower, GRID*n), Q(upper, GRID*n)


def ranges(fit):
    gamma, printed = map(Q, (fit["Gamma_K"], fit["printed_ratio"]))
    ratio = Q(SOURCE["J0_K"])/(2*gamma)
    return min(ratio, printed), max(ratio, printed), gamma


def _window(low, high, gamma, t, size, h):
    lo, hi = gap(low, high, gamma, t)
    d = 2*hi/(1-high)
    plan = budget(low, high, d, size, h)
    return plan, lo, hi


def _check_fit(fit):
    lo, hi, gamma = ranges(fit)
    if hi > Q(".9"):
        raise ValueError("no boundary certificate here for the near-critical fit")
    return lo, hi, gamma, (32, 12) if hi < Q(".7") else (48, 23)


def _margins(g):
    def determinant(i, s):
        a = -g[s]
        if i == 1:
            return a
        b, c = -g[0], -g[2*s]
        if i == 2:
            return a*a-b*c
        d, e = -g[-s], -g[3*s]
        return a*(a*a-b*c)-b*(c*a-b*e)+d*(c*c-a*e)

    cases = []
    for i in (1, 2, 3):
        xx = determinant(i, 1)
        yy = determinant(i, -1)
        zz = g[0].square()-g[i]*g[-i]
        cases.append(xx-yy+zz-1)

    return cases


def _display(values, pads):
    return [[down(min(v[i].lo for v in values)-p, 12),
             up(max(v[i].hi for v in values)+p, 12)]
            for i, p in enumerate(pads)]


def cold_margins(low, high, gamma, t, sites=8):
    """Enclose all temperatures between zero and t in one calculation."""
    _, hi = gap(low, high, gamma, t)
    r = (high-low)/(2*sites*(1-high**2))+hi/(1-high)+Q(1, 10**44)
    values = []
    for j in range(sites):
        mid = low+(high-low)*Q(2*j+1, 2*sites)
        values.append(_margins({i: I(a-r, a+r) for i, a in coefficients(mid, 4).items()}))
    return _display(values, [0]*3)


@lru_cache(maxsize=128)
def _fourier(ratio, gamma, t):
    """Real Fourier coefficients at one ratio, including the analytic tail."""
    if not (0 < ratio <= Q(".81") and 13 <= gamma <= 17 and 0 <= t <= 20):
        raise ValueError("outside the analytic strip estimate")
    n = 256
    x, y = int(ratio*GRID), ceil(ratio*GRID)
    half = _dyadic_cosines(n//2)
    co = half+half[-2:0:-1]
    sums = {j: [0, 0] for j in range(-3, 4)}
    for k, (a, b) in enumerate(half):
        e0 = isqrt((GRID-y)**2+2*x*(GRID-b))
        e1 = 1+isqrt((GRID-x)**2+2*y*(GRID-a))
        p = _exp_minus(gamma*e1/(t*GRID), False) if t else 0
        q = _exp_minus(gamma*e0/(t*GRID), True) if t else 0
        factor = _div_range(_div_range((GRID-q, GRID-p), (GRID+p, GRID+q)), (e0, e1))
        mult = 1 if k in (0, n//2) else 2
        for j, total in sums.items():
            f, g = _mul_range(co[(j-1)*k % n], (x, y))
            u, v = co[j*k % n]
            lo, hi = _mul_range((u-g, v-f), factor)
            total[0] += mult*lo
            total[1] += mult*hi
    eps = Q(13, 10**12)
    return {j: I(Q(a, n*GRID)-eps, Q(b, n*GRID)+eps) for j, (a, b) in sums.items()}


def pair_test(low, high, gamma, t):
    """Decide each separation independently of the whole-interval flags.

    Separability propagates outwards and entanglement inwards. A box
    crossing zero never gets silently classified as separable.
    """
    if 0 < low <= high <= Q(".81") and 13 <= gamma <= 17 and t <= 20:
        step = (high-low)/4
        # Linear interpolation on each subinterval with a uniform
        # curvature bound on the margin. See paper/interval.tex.
        vals = [_margins(_fourier(low+j*step, gamma, t)) for j in range(5)]
        pads = [step**2*(2*(8*j+4*j*(j-1))+24)/(8*(1-high)**2) for j in (1, 2, 3)]
        bounds = _display(vals, pads)
    elif t:
        bounds = warm_pairs(low, high, gamma, t)["margins"]
    else:
        bounds = cold_margins(low, high, gamma, t)
    positive = max([0]+[j for j, (a, _) in enumerate(bounds, 1) if Q(a) > 0])
    nonpositive = min([4]+[j for j, (_, b) in enumerate(bounds, 1) if Q(b) <= 0])
    if positive >= nonpositive:
        raise ArithmeticError("conflicting pair bounds")

    def decision(j):
        return "entangled" if j <= positive else "separable" if j >= nonpositive else "open"

    return dict(margins=bounds, at_one=decision(1), at_two=decision(2),
                at_three=decision(3), from_three="separable" if nonpositive <= 3 else "open")


def competitor(low, high, gamma, t, larger=None):
    """Sufficient block size to reproduce both exact ideal means separately."""
    lo, hi = gap(low, high, gamma, t)
    if not lo:
        return None
    a = larger or (Q(".68") if high < Q(".67") else Q(".83"))
    if not high < a < 1:
        raise ValueError("the comparison ratio must lie above the fitted one")
    # m0 decreases with lambda and x0 increases.
    ref, other = coefficients(high, 2), coefficients(a, 2)
    pad = Q(1, 10**42)
    if ref[0]-hi/(1-high)-pad <= other[0] or -coefficients(low, 2)[1] <= hi/(1-high)+pad:
        return None
    slack = lo*(1/a-1)/(1-low)
    return ceil((-other[1]+pad)/slack)


def thermal(fit, t, n, full=True):
    low, high, gamma, (width, h) = _check_fit(fit)
    if type(n) is not int or n < width or t < 0:
        raise ValueError("interval shorter than frame or negative temperature")
    plan, lo, hi = _window(low, high, gamma, t, width, h)
    w = weight(plan, n)
    pair = pair_test(low, high, gamma, t)
    out = dict(material=SOURCE["material"], field_T=fit["field_T"],
               kind="ideal Ising fit sensitivity", source=SOURCE["source"], temperature_K=str(t),
               assumptions=SOURCE["limits"], ratio=list(map(str, (low, high))), field_K=str(gamma),
               score_deficit=[down(lo, 32), up(hi, 32)],
               interval_sites=n, genuine_weight_lower=down(w, 12),
               status="genuinely entangled" if w else "open",
               through=plan["certified_through"], from_sites=width,
               blocks_suffice=competitor(low, high, gamma, t), pair_test=pair)
    out["biseparable_from"] = upper_size(gamma*(1+high), t)
    if out["biseparable_from"] and w and n >= out["biseparable_from"]:
        raise ArithmeticError("GME and biseparability certificates conflict")
    if out["biseparable_from"] and n >= out["biseparable_from"]:
        out["status"] = "biseparable"
    if full:
        out["proof"] = plan
    else:
        out["cost"] = {k: v for k, v in plan.items() if k != "edge_bounds"}
    return out


def upper_size(max_energy, t):
    """Any sufficiently long reduced interval is biseparable.

    An explicit sufficient size for even Jordan-Wigner Gaussian states.
    For x = max_energy/T above 20 use p = exp(-x)/4, a lower bound on
    the independent Majorana error probability that can be extracted.
    The displayed integer is conservative. See paper/interval.tex.
    """
    if not t:
        return None
    x = max_energy/t
    if x > 1500:
        # The elementary sufficient length would take over 1300
        # decimal digits. The theorem still applies.
        return None
    # Below x=20, improve the error probability by enclosing the
    # extreme Majorana covariance directly. A sufficient inequality
    # is (n-1)*p^2 >= log(1/p^2).
    if x <= 20:
        q = I(-x).exp()
        r = (1-q)/(1+q)
        p = ((1-r.sqrt())/2).lo
        lhs, rhs = 0, 100000
        while rhs-lhs > 1:
            mid = (lhs+rhs)//2
            if I(Q(-mid, 1000)).exp().hi <= p*p:
                rhs = mid
            else:
                lhs = mid
        if I(Q(-rhs, 1000)).exp().hi > p*p:
            raise ArithmeticError("log bound out of range")
        return 1+ceil(Q(rhs, 1000)/(p*p))
    # At lower temperatures use p=exp(-x)/4 and log(16)<2.773.
    k = max(1, ceil(x))
    e2 = (I(2*x/k).exp().hi)**k
    return 1+ceil(16*(Q("2.773")+2*x)*e2)


def _mul_range(a, b):
    v = [x*y for x in a for y in b]
    return min(v)//GRID, -((-max(v))//GRID)


def _div_range(a, b):
    if b[0] <= 0:
        raise ValueError("interval division requires positive endpoints")
    return _mul_range(a, (GRID*GRID//b[1], -((-GRID*GRID)//b[0])))


@lru_cache(maxsize=48)
def warm_pairs(low, high, gamma, t, n=1024):
    """Direct quadrature of the nearest three Fourier coefficients, g0,g±1.

    Only the first pair is needed to test all fixed bipartitions here.
    """
    c = _dyadic_cosines(n)
    cells = mesh(low, high, n)
    lo = int(low*GRID)
    hi = ceil(high*GRID)
    sums = [[0, 0] for _ in range(3)]
    for j in range(n):
        a, b = cells[j][0], cells[j+1][1]
        p = _exp_minus(gamma*b/(t*GRID), False)
        q = _exp_minus(gamma*a/(t*GRID), True)
        factor = _div_range((GRID-q, GRID-p), (GRID+p, GRID+q))
        u, v = c[j+1][0], c[j][1]
        x, y = _mul_range((u, v), (lo, hi))
        tmin = 0 if u <= 0 <= v else min(u*u, v*v)
        tmax = max(u*u, v*v)
        e, f = _mul_range((2*tmin//GRID-GRID, -((-2*tmax)//GRID)-GRID), (lo, hi))
        raw = ((GRID-y, GRID-x), (u-hi, v-lo), (u-f, v-e))
        for z, arr in zip(raw, sums, strict=True):
            lower, upper = _mul_range(_div_range(z, (a, b)), factor)
            arr[0] += lower
            arr[1] += upper
    m, g, y = [I(Q(u, n*GRID), Q(v, n*GRID)) for u, v in sums]
    score = m.square()-g*y+y-g-1
    return dict(margins=[score.display(12)],
                coefficients=[z.display(12) for z in (m, g, y)])


def study():
    return dict(inputs=SOURCE,
                model_results=[thermal(f, Q(t), 100000, full=False)
                               for f in SOURCE["fits"][1:] for t in SOURCE["temperatures_K"]],
                near_critical="No certificate tabulated for the 5.4 T fit.",
                interpretation="Certified through is a sufficient length range for reduced intervals. "
                               "Blocks suffice refers only to matching two means. "
                               "Biseparable from applies to the model state itself.")
