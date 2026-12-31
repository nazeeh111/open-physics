"""Exact arithmetic tests for investigations/bootstrap.md. No dependencies."""

from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial, lcm


def require(ok, reason):
    if not ok:
        raise AssertionError(reason)


def prefix(x, n):
    return sum(Q(x**i, factorial(i)) for i in range(n + 1))


def exp_tail_upper(x, n):
    """Upper bound for exp(x) minus its Taylor polynomial through n."""
    require(0 <= x < n + 2, "tail ratio")
    return Q(x ** (n + 1), factorial(n + 1)) / (1 - Q(x, n + 2))


def poisson_upper(x, n):
    return exp_tail_upper(x, n) / prefix(x, n)


def enclosure(lo, hi, places=10):
    """Return outward decimal endpoints. Decisions always use exact fractions."""
    factor = 10**places
    a = (lo.numerator * factor) // lo.denominator
    b = -((-hi.numerator * factor) // hi.denominator)

    def render(n):
        return f"{n // factor}.{n % factor:0{places}d}"

    require(0 <= a <= b and lo <= hi, "positive interval")
    return f"[{render(a)}, {render(b)}]"


def check_sd():
    # Reverse/forward product contains all terms through total degree N.
    # Check binomial sums and the derivative cancellation coefficient by
    # coefficient in the derivative variable v=beta*(1-u).
    for n in range(1, 25):
        for j in range(2 * n + 1):
            terms = [comb(j, k) for k in range(j + 1) if max(k, j - k) <= n]
            require(sum(terms) <= 2**j, "upper product order")
            require((sum(terms) == 2**j) == (j <= n), "lower product order")
        for j in range(n + 1):
            residue = Q(1, factorial(j))
            if j < n:
                residue -= Q(j + 1, factorial(j + 1))
            require(residue == (Q(1, factorial(n)) if j == n else 0), "derivative")

    # One actual SU(2) Wilson plaquette at beta=1. The normalized Haar class
    # density is (2/pi)*sqrt(1-u^2) du. The radial SD identity gives
    # m[k+2] = m[k] + k*m[k-1] - (k+3)*m[k+1].
    # m[k]=a[k]+b[k]*m[1]. The inequalities |m[k]|<=1 give a rational bracket.
    a, b = [1, 0], [0, 1]
    lo, hi = Q(-1), Q(1)
    for k in range(20):
        for seq in (a, b):
            seq.append(seq[k] + k * seq[k - 1] - (k + 3) * seq[k + 1])
        limits = [Q(sign - a[-1], b[-1]) for sign in (-1, 1)]
        lo, hi = max(lo, min(limits)), min(hi, max(limits))
    require(0 < hi - lo < Q(1, 10**18), "nonempty narrow SD interval")

    # Independent interval for I_2(1)/I_1(1).
    def bessel(j, n=14):
        def term(k):
            return Q(1, 2 ** (2 * k + j) * factorial(k) * factorial(k + j))
        base = sum(term(k) for k in range(n + 1))
        return base, base + term(n + 1) / (1 - Q(1, 4 * (n + 2) * (n + 2 + j)))

    a1, b1 = bessel(1)
    a2, b2 = bessel(2)
    require(lo <= a2 / b1 <= b2 / a1 <= hi, "SD vs Haar-Bessel")
    print("SU(2) single plaquette mean", enclosure(lo, hi, 18))


def check_cube():
    # Open cube. Verify face signs, occupied cycles and the analytic rational cap.
    vertices = range(8)
    edges = [(x, i) for x in vertices for i in range(3) if not (x >> i) & 1]
    faces = []
    for x in vertices:
        for i in range(3):
            for j in range(i + 1, 3):
                if (x >> i) & 1 or (x >> j) & 1:
                    continue
                face = [(x, i), (x, j), (x ^ (1 << i), j), (x ^ (1 << j), i)]
                parity = sum((y & ((1 << d) - 1)).bit_count() for y, d in face)
                require(parity % 2 == 1, "center sign")
                faces.append(set(face))
    require(len(edges) == 12 and len(faces) == 6, "cube dimensions")
    require(all(f - g for f in faces for g in faces if f != g), "Haar cross term")
    minimum = len(edges)
    for mask in range(1, 1 << len(edges)):
        deg = [0] * 8
        for i, (x, d) in enumerate(edges):
            if mask & (1 << i):
                deg[x] += 1
                deg[x ^ (1 << d)] += 1
        if 1 not in deg:
            minimum = min(minimum, mask.bit_count())
    require(minimum == 4, "smallest occupied graph")
    cap = (prefix(6, 32) + exp_tail_upper(6, 32)) / (4**minimum * Q(7, 4))
    require(cap < Q(901, 1000), "cube ratio")
    print("SU(2) open spatial cube upper bound", enclosure(prefix(6, 32) / 448, cap))


def fusion_step(coeff):
    """Multiply by chi_1 in SU(2)'s character basis."""
    result = [0] * (len(coeff) + 1)
    for j, value in enumerate(coeff):
        if j:
            result[j - 1] += value
        result[j + 1] += value
    return result


def characters(n):
    # Coefficients of 2^n n! a_n(1 + chi_1/2) as nonnegative integers.
    result = [0] * (n + 1)
    row = [1]
    for k in range(n + 1):
        factor = 2 ** (n - k) * (factorial(n) // factorial(k))
        for j, value in enumerate(row):
            result[j] += factor * value
        nxt = fusion_step(row)
        for j, value in enumerate(row):
            nxt[j] += 2 * value
        row = nxt
    require(sum((j + 1) * b for j, b in enumerate(result))
            == (2**n * factorial(n)) * prefix(2, n), "evaluation at identity")
    return result


def matrix(b, kinetic):
    return [[s**2 * t**2 * sum(b[abs(i - j):i + j + 1:2])
             for j, t in enumerate(kinetic)] for i, s in enumerate(kinetic)]


def multiply(x, y):
    yt = list(zip(*y))
    return [[sum(a * b for a, b in zip(u, v)) for v in yt] for u in x]


def trace(x):
    return sum(row[i] for i, row in enumerate(x))


def count_above(x, t):
    """Inertia of x-tI by exact symmetric elimination."""
    a = [[v - t if i == j else v for j, v in enumerate(row)]
         for i, row in enumerate(x)]
    count = 0
    while a:
        if a[0][0] == 0:
            i = next((i for i, row in enumerate(a) if row[i]), None)
            if i is None:
                # A block with zero diagonal and a nonzero off-diagonal has
                # one positive and one negative eigenvalue. Eliminate both.
                pair = next(((i, j) for i, row in enumerate(a)
                             for j, value in enumerate(row) if value), None)
                if pair is None:
                    break
                i, j = pair
                keep = [k for k in range(len(a)) if k not in pair]
                a = [[a[s][t] - (a[s][i] * a[j][t] + a[s][j] * a[i][t]) / a[i][j]
                      for t in keep] for s in keep]
                count += 1
                continue
            a[0], a[i] = a[i], a[0]
            for row in a:
                row[0], row[i] = row[i], row[0]
        pivot = a[0][0]
        require(pivot != 0, "exact threshold hits a leading minor")
        count += int(pivot > 0)
        a = [[v - row[0] * u / pivot for v, u in zip(row[1:], a[0][1:])]
             for row in a[1:]]
    return count


def ratio_enclosure(j):
    # Keep a principal block. The difference of the two Gram products with
    # and without later rows is PSD, with norm no greater than its trace.
    k, scale = 4, j[0][0]
    block = [[Q(v, scale) for v in row[:k]] for row in j[:k]]
    rest = Q(trace(j), scale) - trace(block)
    require(rest >= 0, "positive omitted diagonal")
    bounds = []
    for index in (0, 1):
        lo, hi = Q(0), Q(2)
        require(trace(block) < hi, "initial spectral enclosure")
        for _ in range(48):
            mid = (lo + hi) / 2
            if count_above(block, mid) > index:
                lo = mid
            else:
                hi = mid
        bounds.append((lo, hi + rest))
    return bounds[1][0] / bounds[0][1], bounds[1][1] / bounds[0][0]


def check_square():
    n = 16
    b = characters(n)
    multiplier = lcm(*range(1, n + 2))
    v = [x * multiplier // (j + 1) for j, x in enumerate(b)]
    j = matrix(b, v)
    lower, upper = ratio_enclosure(j)
    t = poisson_upper(2, n)
    lower *= (1 - t)**6
    upper = upper / (1 - t)**2 + 1 - (1 - t)**4
    require(Q(1, 1000) < lower < upper < Q(1, 100), "nontrivial transfer bounds")
    require(upper - lower < Q(1, 10**9), "transfer error tolerance")
    print("SU(2) open spatial square true transfer ratio", enclosure(lower, upper, 11))

    # Periodic calculation for chi_1, ell=8, s=h=1 and r=1/2.
    ell, r = 8, Q(1, 2)
    b1 = fusion_step(b)
    f, ff = matrix(b1, v), matrix(fusion_step(b1), v)
    powers = [[[int(x == y) for x in range(n + 1)] for y in range(n + 1)]]
    for _ in range(ell):
        powers.append(multiply(powers[-1], j))
    z = trace(powers[-1])
    mean = Q(trace(multiply(f, powers[ell - 1])), z)
    variance = Q(trace(multiply(ff, powers[ell - 1])), z) - mean**2

    def corr(k):
        left = multiply(f, powers[k - 1])
        right = multiply(f, powers[ell - k - 1])
        return Q(trace(multiply(left, right)), z)

    require(0 < variance < 4 and corr(1) == corr(ell - 1), "periodic symmetries")
    raw = r * corr(1) + corr(3) - (1 + r) * corr(2)
    error = 2 * (1 + r) * ((1 - t)**(-6 * ell) - 1) * variance
    require(raw > error > 0, "periodic signed raw check with all tails")
    print("SU(2) square periodic chi_1 raw", enclosure(raw - error, raw + error, 10))


def check_failures():
    x = Q(15, 16)
    periodic = [x**k + x**(100 - k) for k in (1, 2, 3)]
    require(periodic[0] / 2 + periodic[2] - 3 * periodic[1] / 2 < 0,
            "thermal excited exchange must fail")

    # A smaller exact model for the logic of the invisible binary channel.
    # Independent SU(2) Haar observations are tilted by a hidden stationary
    # binary chain. Its eigenvalue x is uniform in [0,1], fixed along a path.
    # h(theta)=sign(cos(M theta)), M=D+3. Haar integrals of h*chi_j are
    # differences of the j and j+2 cosine coefficients below, divided by pi.
    for d in range(24):
        m = d + 3

        def cosine(k):
            if k % m or (k // m) % 2 == 0:
                return Q(0)
            u = k // m
            return Q(2 * (-1)**((u - 1) // 2), u)

        require(all(cosine(j) == cosine(j + 2) for j in range(d + 1)), "low data")
        require(cosine(d + 1) - cosine(d + 3) == -2, "visible next character")
    values = [Q(1, 4 * (j + 1)) for j in (2, 3, 4)]
    raw = values[0] / 2 + values[2] - 3 * values[1] / 2
    require(raw == -Q(1, 480), "gapless uniform spectral mixture")
    print("Thermal exchange fails as expected. Binary channel raw", raw)


def check_assignment():
    def score(x):
        return max(Q(0), (1 - x) * (x - Q(1, 2)))

    # Test the exact weighted assignment inequality on nonsymmetric matrices.
    for dim in range(2, 7):
        slots = range(dim)
        for seed in range(6):
            c = [[(11 * i + 7 * j + seed * (i - j)**2) % 19 for i in slots] for j in slots]
            y = [[(5 * i - 2 * j + seed * (i + j)**3) % 17 - 8 for i in slots] for j in slots]
            optimum = max(sum(c[j][i]**2 for i, j in enumerate(p)) for p in permutations(slots))
            gram = multiply(list(zip(*y)), y)
            lhs = sum(c[j][i] * y[j][i]**2 for i in slots for j in slots)**2
            require(lhs <= optimum * sum(v*v for row in gram for v in row), "assignment inequality")

    # Actual exponents in (20)-(22), all amplitudes rational or given by
    # their exact rational squared moduli on a matching.
    vals = [Q(1), Q(5, 6), Q(3, 4), Q(2, 3), Q(1, 2), Q(1, 4)]
    slots = range(len(vals))
    ell, w, s, h, d = 24, 3, 2, 1, 2
    b = 2*w + s
    z = sum(t**ell for t in vals)
    weights = [t**ell / z for t in vals]
    g = [[score((t / u)**h) for u in vals] for t in vals]

    def matching_weight(p):
        return sum(weights[i] * g[j][i]**2 for i, j in enumerate(p))

    assignment = max(permutations(slots), key=matching_weight)
    optimal = matching_weight(assignment)
    require(optimal > 0, "nontrivial assignment")

    def raw(squares):
        def corr(lag):
            return sum(vals[i]**(ell-2*w-lag) * vals[j]**lag * squares[j][i]
                       for i in slots for j in slots) / z
        return corr(s) / 2 + corr(s+2*h) - 3*corr(s+h) / 2

    def fourth(gram):
        return sum(vals[i]**(ell-2*b-d) * vals[k]**d * gram[i][k]**2
                   for i in slots for k in slots) / z

    for seed in range(9):
        a = [[(3*i - 5*j + seed*(i+j+1)) % 11 - 5 if g[j][i] else 0
              for i in slots] for j in slots]
        gram = [[sum(vals[j]**s * a[j][i] * a[j][k] for j in slots)
                 for k in slots] for i in slots]
        value = raw([[u*u for u in row] for row in a])
        require(value < 0 and value**2 <= optimal * fourth(gram), "weighted four-mark bound")
    squares = [[Q(0) for _ in slots] for _ in slots]
    gram = [[Q(0) for _ in slots] for _ in slots]
    for i, j in enumerate(assignment):
        squares[j][i] = g[j][i] * vals[i]**b / vals[j]**s
        gram[i][i] = vals[j]**s * squares[j][i]
    require(-raw(squares) == fourth(gram) == optimal, "exact attainment")
    print("Sharp six-level assignment", enclosure(optimal, optimal, 14))

    # Many excited states versus a single available target.
    for period in (4, 8, 16, 32, 64, 128):
        n = 4**period
        a, x = Q(1, 4), Q(3, 16)
        weight = n * a**period * score(x/a)**2 / (1 + n*(a**period + x**period))
        require(weight == 1 / (256*(2 + Q(3, 4)**period)), "multiplicity example")
        n = period
        a, x = Q(1) - Q(1, period**2), Q(3, 4)
        z = 1 + (n-1)*a**period + x**period
        # Either the top state takes x, or it takes one a and an a takes x.
        weight = max(score(x)**2, score(a)**2 + a**period * score(x/a)**2) / z
        require(weight <= Q(2, 256) / (1 + (n-1)*a**period), "target congestion")


def check_rank():
    # Assign to duplicated sources by dynamic programming over used targets.
    vals = [Q(1), Q(8, 9), Q(3, 4), Q(3, 5), Q(5, 12), Q(1, 3)]
    dim = len(vals)
    z = sum(x**16 for x in vals)
    weights = [x**16 / z for x in vals]
    r = Q(1, 2)
    for k in range(3):
        center = r + (1-r) / (2*k + 2)
        maximum = (1-center)**(2*k+1) * (center-r)

        def score(x):
            return max(Q(0), (1-x)**(2*k+1) * (x-r) / maximum)**2
        edge = [[weights[i] * score(y / x) for y in vals] for i, x in enumerate(vals)]
        require(score(center) == 1 and score(r) == score(1) == 0, "polynomial maximum")
        dp = {0: Q(0)}
        for copies in range(1, 9):
            for i in range(dim):
                prev = dp
                dp = prev.copy()
                for mask, old in prev.items():
                    for j, gain in enumerate(edge[i]):
                        if not mask & (1 << j) and gain:
                            new = mask | (1 << j)
                            dp[new] = max(dp.get(new, Q(0)), old + gain)
            matched = max(dp.values()) / copies
            for factor in (2, 3, 4):
                missing = sum(prob for i, prob in enumerate(weights, start=1)
                              if factor*i > dim or vals[factor*i - 1] <= r*vals[i-1])
                require(matched <= 1 - missing + Q(factor, copies), "rank test")
    # Finite geometric spectra, B=2, t=1, lattice step 1. The number of
    # retained states grows like P^2 and is even in all these tests.
    def deficit(period, ratio):
        count = period**2
        rho = ratio**period
        overlap = ratio * (1 - (ratio*rho)**(count//2)) / (1 - ratio*rho)
        return 1 - overlap * (1-rho) / (1-rho**count)

    prior = Q(1)
    for period in (4, 8, 16, 32):
        gapless = deficit(period, Q(period, period+1))
        massive = deficit(period, Q(1, 2))
        require(0 < gapless < prior and gapless < Q(2, period), "finite deficits can vanish")
        require(Q(1, 2) < massive < Q(1, 2) + Q(1, 2**period), "fixed mass deficit")
        prior = gapless
    print("Rank checks. P=32 shrinking gap", enclosure(gapless, gapless, 8),
          "fixed gap", enclosure(massive, massive, 10))


if __name__ == "__main__":
    check_sd()
    check_cube()
    check_square()
    check_failures()
    check_assignment()
    check_rank()
