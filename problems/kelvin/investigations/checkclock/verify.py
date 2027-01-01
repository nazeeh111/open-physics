"""A rational lower bound for the dimension-three Novaga–Song clock integral.

Run Python 3.10+ with assertions. See README.md for the error proof.
Only exact integers and fractions enter the calculation.
"""

from fractions import Fraction as Q
from math import isqrt, prod

if not __debug__:
    raise SystemExit("Run with assertions enabled")


SIGMA = Q(7, 20)
R, T = Q(7, 2), Q(36, 5)
NR, NT = 70, 90
S = 1 << 144                     # scale of the node sums
H = 1 << 512                     # scale before Gaussian cancellations
QUAD_ERROR = Q(1, 10**13)        # bound for the mean on the rectangle


def ceildiv(a, b):
    return -((-a) // b)


def multiply(p, q):
    out = [Q()] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def mean(p):
    """Average on [-1,1] for a polynomial in ascending powers."""
    return sum(p[i] / (i+1) for i in range(0, len(p), 2))


def rule():
    # All entries define rational nodes. Their provenance is irrelevant.
    positive = [Q(x, 10**24) for x in (
        95012509837637440185319, 281603550779258913230460,
        458016777657227386342419, 617876244402643748446671,
        755404408355003033895101, 865631202387831743880467,
        944575023073232576077988, 989400934991649932596154,
    )]
    nodes = [-x for x in reversed(positive)] + positive
    assert len(set(nodes)) == 16 and all(abs(x) < 1 for x in nodes)
    p = [Q(1)]
    for x in nodes:
        p = multiply(p, [-x, Q(1)])
    c = mean(multiply(p, p))
    weights, slopes = [], []
    for x in nodes:
        others = [y for y in nodes if y != x]
        l = [1 / prod(x-y for y in others)]
        for y in others:
            l = multiply(l, [-y, Q(1)])
        ll = multiply(l, l)
        b = mean(multiply(ll, [-x, Q(1)]))
        a = mean(ll) - 2*b*sum(1/(x-y) for y in others)
        weights.append(a)
        slopes.append(b)
    assert min(weights) > 0 and sum(weights) == 1
    # Independent exact tests of Hermite moments through degree 31.
    for k in range(1, 32):
        value = sum(x**(k-1) * (x*a + k*b)
                    for x, a, b in zip(nodes, weights, slopes))
        assert value == Q(int(k % 2 == 0), k+1)
    defect = sum(map(abs, slopes))
    assert 0 < c < Q(361, 10**12) and defect < Q(1, 10**20)
    # Complex radii 1/25 and 3/50 are justified in README.md.
    errors = []
    for length, panels, radius in [(R, NR, Q(1, 25)), (T, NT, Q(3, 50))]:
        ratio = length / (2*panels*radius)
        errors.append(38 * (ratio*defect + c*ratio**32))
    assert sum(errors) < QUAD_ERROR
    return [(x, (S*w)//1) for x, w in zip(nodes, weights)]


def mesh(nodes, length, panels):
    for i in range(panels):
        for x, w in nodes:
            yield length*(2*i+1+x)/(2*panels), w


def arctan_inverse(m):
    # Enclose H atan(1/m) between consecutive alternating partial sums.
    lo = hi = 0
    for j in range(161):
        d = (2*j+1)*m**(2*j+1)
        if j == 160:
            return lo, hi + ceildiv(H, d)
        a = H if j%2 == 0 else -H
        lo += a // d
        hi += ceildiv(a, d)


a0, a1 = arctan_inverse(5)
b0, b1 = arctan_inverse(239)
PI_LO, PI_HI = 16*a0-4*b1, 16*a1-4*b0
assert 3*H < PI_LO < PI_HI < 4*H
C_LO = isqrt(H**3 // (2*PI_HI))
C_HI = isqrt(H**3 // (2*PI_LO)) + 1


def gaussian(x):
    """Return lower and upper endpoints of H times Phi(x), then H times phi(x)."""
    a, b = abs(x.numerator), x.denominator
    assert a <= 13*b
    tlo = thi = H
    elo = ehi = ilo = ihi = 0
    # t_j = H (x²/2)^j / j!. Terms 0..400, then omit or subtract 401.
    for j in range(401):
        l, h = (tlo, thi) if j%2 == 0 else (-thi, -tlo)
        elo += l
        ehi += h
        ilo += l // (2*j+1)
        ihi += ceildiv(h, 2*j+1)
        den = 2*b*b*(j+1)
        tlo = tlo*a*a // den
        thi = ceildiv(thi*a*a, den)
    elo -= thi
    ilo -= ceildiv(thi, 803)
    assert 0 < elo <= ehi and 0 < ilo <= ihi
    phi0, phi1 = elo*C_LO // H, ceildiv(ehi*C_HI, H)
    lower = H//2 + a*ilo*C_LO // (b*H)
    upper = H//2 + ceildiv(a*ihi*C_HI, b*H)
    if x < 0:
        lower, upper = H-upper, H-lower
    assert 0 < lower <= upper < H
    return lower, upper, phi0, phi1


def ball(r):
    """Enclose S times the probability for the radius-one ball."""
    a, b, c, d = gaussian((1-r)/SIGMA)
    e, f, g, h = gaussian((1+r)/SIGMA)
    k = SIGMA/r
    lo = (S*(a+e-H + k*(g-d)))//H
    hi = -((-S*(b+f-H + k*(h-c)))//H)
    assert 0 < lo <= hi < S and hi-lo <= 2
    return lo, hi


def twice_atanh_lower(n, d):
    """Positive partial sum for S times 2 atanh(n/d), rounded down."""
    assert 0 <= 3*n <= d
    z = S*n//d
    y = z*z//S
    v = 0
    for i in range(99, 0, -2):
        v = S//i + y*v//S
    return (2*z*v)//S


LOG2 = twice_atanh_lower(1, 3)


def neglog_lower(x):
    """Lower bound for -S log(x/H), 0 < x <= H."""
    k = H.bit_length() - x.bit_length()
    if x << k > H:
        k -= 1
    y = x << k
    assert k >= 0 and H//2 <= y <= H
    return k*LOG2 + twice_atanh_lower(H-y, H+y)


def powers():
    # Upper bounds for S exp(-j 2^(14*i-48)), by positive products.
    # The starting value uses exp(-z) <= 1-z+z²/2.
    base = S - (S >> 48) + (S >> 97)
    rows = []
    for _ in range(4):
        row = [S]
        for j in range(1, 1 << 14):
            row.append(ceildiv(row[-1]*base, S))
        base = ceildiv(row[-1]*base, S)
        rows.append(row)
    return rows


def upper_exp(code, rows):
    """Upper bound for S exp(-code/2^48), capping the exponent at 64."""
    a, b, c, d = rows
    if code >= 1 << 54:
        return d[1 << 12]
    mask = (1 << 14)-1
    num = a[code & mask]*b[code >> 14 & mask]*c[code >> 28 & mask]*d[code >> 42]
    return ceildiv(num, S**3)


def certify():
    nodes = rule()
    rows = powers()
    times = []
    for t, weight in mesh(nodes, T, NT):
        lo, hi, _, _ = gaussian(t)
        first = neglog_lower(hi)
        second = neglog_lower(H-lo)
        times.append((weight, first << 48, second << 48))
    total = 0
    for r, weight in mesh(nodes, R, NR):
        lo, hi = ball(r)
        inside = 0
        for wt, a, b in times:
            val = S - upper_exp(a//hi, rows) - upper_exp(b//hi, rows)
            inside += wt*max(0, val)
        total += weight*((r*r*lo)//1)*inside
    integral = R*T*(Q(total, NR*NT*S**4) - QUAD_ERROR)
    assert integral > 0
    # Avoid all floating roots by comparing positive sixth powers.
    power6 = 8*(36*Q(PI_LO, H))**2*(integral/SIGMA)**6
    low, high = 0, 10*10**12
    assert power6 < 10**6
    while high-low > 1:
        mid = (low+high)//2
        if Q(mid, 10**12)**6 < power6:
            low = mid
        else:
            high = mid
    assert Q(low, 10**12)**6 < power6
    assert low > 5_091_118_650_000
    print("rectangle", R, T, "nodes", NR*len(nodes), NT*len(nodes))
    print("error on rectangle mean below", QUAD_ERROR)
    print("radial integral lower bound times 10^15", integral*10**15//1)
    print("normalized value >", f"{low//10**12}.{low%10**12:012d}")


if __name__ == "__main__":
    certify()
