"""Independent integer checks for small-radius second terms.

Run with python3 -BSO prices.py. No dependency imports from the solver or drafts.
Only built-in exact integer arithmetic and Python's standard library are used.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random

T = Counter()


def require(condition, data):
    if not condition:
        raise ValueError(data)


def charge(k, r, s):
    # k^2 times the arithmetic term
    h = gcd(k, r - s)
    u = s % h
    return r * s + min((k - r) * u, r * (h - u))


def cost(k, r, s, p):
    v = (s + p * (r - s)) % k
    return r * s + min((k - r) * v, r * (k - v))


def maxslope(k, r, s, x, y, lo, hi, num, den, tau):
    # Fraction-free version of (ra:robust-charge).
    t = r - s
    clipped = [max(lo, min(hi, z)) for z in x]
    err = sum(abs(v - w) for v, w in zip(clipped, x))
    w = [tau * (den * (k * b - s) + num * (k * a - t)) for a, b in zip(x, y)]
    base = r * s if tau == 1 else r * (k - r)
    bound = charge(k, r, s)
    ans = base * den + sum(sorted(w, reverse=True)[:r])
    require(sum(w) == 0, (k, r, s, x, y))
    require(
        (hi - lo) * (ans + 3 * k * den * err) >= den * bound,
        (k, r, s, x, y, lo, hi, num, den, tau, err),
    )
    T["clipped signed slopes"] += 1
    if err and (hi - lo) * ans < den * bound:
        T["changes that need the error allowance"] += 1
    if err == 0 and (hi - lo) * ans == den * bound:
        T["sharp signed slopes"] += 1


def arithmetic():
    # Census all possible slopes modulo k at breakpoints d<=k/r+1.
    # For larger denominators d c_± >= (k/r)ab = b >= χ.
    for k in range(3, 44):
        for r in range(2, k):
            for s in range(1, min(k - r, r - 1) + 1):
                C = charge(k, r, s)
                v = min((cost(k, r, s, p), p) for p in range(k))
                require(v[0] == C and r * s <= C <= k * s, (k, r, s, C, v))
                for d in range(1, k // r + 1):
                    z = d * s % k
                    for n in range(k // gcd(k, r - s)):
                        emin = min(
                            d * r * s + min((k - r) * z, r * (k - z)),
                            d * r * (k - r) + min((k - r) * (k - z), r * z),
                        )
                        require(emin >= C, (k, r, s, C, d, n))
                        z = (z + r - s) % k
                        T["signed denominator tests"] += 2
                # A very large integer slope with arbitrary offset, testing translation.
                p = v[1] - k * 10**35
                f, e = divmod(s + p * (r - s), k)
                x = [int(j < r - s) for j in range(k)]
                y = [f + int(j < e) - p * a for j, a in enumerate(x)]
                maxslope(k, r, s, x, y, 0, 1, p, 1, 1)
                T["pairs"] += 1
    require(T["sharp signed slopes"] == T["pairs"], T)
    for k in range(3, 5):
        for r in range(2, k):
            for s in range(1, min(k - r, r - 1) + 1):
                for xx in product(range(-1, 3), repeat=k - 1):
                    x = (*xx, r - s - sum(xx))
                    for yy in product(range(-1, 2), repeat=k - 1):
                        y = (*yy, s - sum(yy))
                        knots = {Fraction(0)}
                        for i in range(k):
                            for j in range(i):
                                if x[i] != x[j]:
                                    knots.add(Fraction(y[j] - y[i], x[i] - x[j]))
                        for p in knots:
                            for sign in (-1, 1):
                                for lo, hi in [(0, 1), (min(x), max(x))]:
                                    maxslope(
                                        k, r, s, x, y, lo, hi, p.numerator, p.denominator, sign
                                    )
    # Rare outlier with huge N and huge price, keeping total y small.
    rng = Random(152)
    for k in (8, 17, 33, 63, 125, 256, 413):
        r, s = (3 * k) // 8, k // 8
        for rep in range(20):
            den = rng.randrange(1, 100)
            n = rng.randrange(10**28, 10**29) * (-1) ** rep
            num = den * n + rng.randrange(den)
            x = [int(i < r - s) for i in range(k)]
            i, j = rng.sample(range(k), 2)
            outlier = rng.randrange(10**9, 10**13)
            x[i] += outlier
            x[j] -= outlier
            y = [((s * den + num * (r - s - k * z)) // (den * k)) for z in x]
            for i in rng.sample(range(k), s - sum(y)):
                y[i] += 1
            for tau in (-1, 1):
                maxslope(k, r, s, x, y, 0, 1, num, den, tau)


def slopes():
    # The tighter finite lower line for H at bounded means.
    # Test every knot of the piecewise affine envelope, with both
    # orders and coincident prices. All calculations scaled by k powers.
    for k in range(3, 54):
        for r in range(2, k):
            for s in range(1, min(k - r, r - 1) + 1):
                for a, b, err in [(13, 8, 2), (19, 19, 0), (67, 68, 1), (1, 3, 10)]:
                    w = min(a, b)
                    t = r - s
                    top = (k - r) * a + s * b
                    bottom = -r * a - (k - s) * b
                    middle = -r * a + s * b
                    rhs = (k - t) * w - k * err
                    # H=max(0,-θ,t/k*((1−t/k)w−err−θ)), breakpoint
                    # candidates at 0, rhs/k, -t rhs/[k(k−t)] and 3 atoms.
                    scale = k - t
                    for M in [
                        0,
                        top * scale,
                        bottom * scale,
                        middle * scale,
                        rhs * scale,
                        -t * rhs,
                    ]:
                        z = r * max(0, top * scale - M) + s * max(0, bottom * scale - M)
                        z += (k - r - s) * max(0, middle * scale - M)
                        low = max(0, -k * M, t * (scale * rhs - M))
                        require(
                            4 * (z - low)
                            <= scale * (4 * k * s * w + k * k * abs(a - b) + 4 * k * t * err),
                            (k, r, s, a, b, M),
                        )
                        T["bounded-mean hinge knots"] += 1


def equal():
    # Actual unrestricted optimum one, including the odd k extra singleton.
    # At the unique largest admissible z, interior pair maximum = 1−z^2.
    # For z=t/u, square and clear denominators before evaluating this test.
    u = 2**36
    for q in (2, 3, 4, 5, 7, 8, 15, 32, 73, 128, 225, 512, 1024):
        A = 4 * (q - 2) ** (q - 2)
        B = q**q * u ** (2 * q - 4)

        def fits(t, q=q, A=A, B=B):
            return A * t ** (2 * q) <= B * (u * u - t * t) ** 2

        lo, hi = 0, u
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if fits(mid):
                lo = mid
            else:
                hi = mid
        require(fits(lo) and not fits(hi), (q, lo, hi))
        for k in range(2, 35):
            r, s = (k + 1) // 2, k // 2
            # Singleton maximum 1+z. Free pairs 1−z^2, unpaired 1+z.
            require(
                (u + lo) ** k * (u - lo) ** s
                == (u * u - lo * lo) ** s * (u + lo) ** (r - s) * (u + lo) ** s,
                (k, q),
            )
            require(2 * k - (r + s) > r and r + s == k, k)
            T["rational paired witnesses"] += 1
        if q >= 225:
            # Equivalent of excess in the log, exp(kappa)=about 3.59.
            require(35 * (2 * q) * (u - lo) < 10 * (u + lo) < 37 * (2 * q) * (u - lo), q)


def unequal(k, r, s):
    # Rational real roots. Write c=1+d/q, A=p q log c,
    # B=(p−1)q log c, d0=−(m+W*) log c. We never raise
    # c to its enormous powers. The test below certifies endpoint maxima.
    C = charge(k, r, s)
    d = Fraction(r * (k - r + s), C)
    p = min(range(k, 2 * k), key=lambda u: cost(k, r, s, u))
    t = r - s
    v0, z = divmod(s + p * t, k)
    high = int(z >= r)
    Wstar = v0 + high
    Ns = [int(i < t) for i in range(k)]
    Ws = [v0 + int(i < z) for i in range(k)]
    w = [W - p * N for W, N in zip(Ws, Ns)]
    m = -min(w)
    pairs = [(i + m + N, i + m) for i, N in zip(w, Ns)]
    d0 = -(m + Wstar)
    h = (3 * (p + 1) * d.numerator + 2 * d.denominator - 1) // (2 * d.denominator)
    q = (1 << h) * 64 * (p + 2)
    require(m >= 0 and -q < d0 < 0 and -d0 * d < q / 4, (k, r, s, m, d0))
    # Minority root log ratios are integer powers of c of magnitude <(p+1)q.
    # log c ≤ d/q and log 2 ≥ 2/3, so |log ratio| ≤ h log 2. Their
    # endpoint distances are ≥2/(1+2^h). |z0|≤|d0|d/(2q)≤1/8.
    # On each half interval inward distance y, the central ratio ≤1−y/4.
    # Therefore max log gain relative to the endpoint is at most
    #   −(q−2(p+2)) y/4 + (p+2)(1+2^h)y ≤ 0.
    require(q - 2 * (p + 2) >= 4 * (p + 2) * (1 + (1 << h)), (k, r, s, q))

    def gain(u, v):
        require(0 <= u <= p + 2 and 0 <= v <= p + 2, (k, r, s, u, v))
        return p * u - (p - 1) * v + d0

    signed = [gain(u, v) for u, v in pairs]
    require(sum(u for u, v in pairs) == k * m + r and sum(v for u, v in pairs) == k * m + s, k)
    require(min(signed) >= 0 or max(signed) <= 0, (k, r, s, p, signed))
    free = max(0, sum(signed))
    # D=2−(r+s+1/2)/k, so each allowed count is in m+{−1,0,1}.
    rows = []
    for x, y in product(range(-1, 2), repeat=2):
        deviation = max(abs(k * x - r), abs(k * y - s), abs(k * (x + y) - r - s))
        if 2 * deviation <= 4 * k - 2 * (r + s) - 1:
            require(x + y <= 1, k)
            rows.append((x, y, max(0, gain(m + x, m + y))))
    V = {(0, 0): 0}
    for j in range(k):
        Y = {}
        for (u, v), before in V.items():
            for x, y, add in rows:
                a, b = u + x, v + y
                if max(abs(a - r), abs(b - s)) > k - 1 - j:
                    continue
                Y[a, b] = min(Y.get((a, b), before + add), before + add)
        V = Y
    exact = k * (V[r, s] - free)
    require(exact == r * (k - r + s) * p - C, (k, r, s, p, V, free, C))
    T["rational direct price checks"] += 1
    T["nonintegral residue"] += C != r * s
    T["upper offset"] += high
    T["max q binary length"] = max(T["max q binary length"], q.bit_length())


def rotation():
    # Test the dyadic-step variant at growing widths.
    # Use H0=N^3 and L about that large for the integer construction.
    for N in [2**10, 2**32, 10**28]:
        H = N**3
        for k in [H // 4, H, H * 3 // 2, H * H + 1, 2**512]:
            if k < H // 4:
                continue
            for i in range(42, 100):
                total = i * k // 100
                r = (k + total + 2) // 4
                s = total - r
                d = Fraction(k - r + s, s)  # g/(ab) = (1−t)/b
                P = 1 << ((k - 1) // (N * N)).bit_length()
                require(k <= P * N * N < 2 * k, (N, k, P))
                u = 2 * round(((2 * H / d - 1) * P / k - 1) / 2) + 1
                p = round(Fraction(1, 2) + Fraction(k * u, 2 * P))
                A = (s + p * (r - s)) % k
                n = (pow(u, -1, P) * round(-Fraction(A * P, k))) % P
                r1, s1 = r + n, s - n
                eps = (s1 + p * (r1 - s1)) % k
                require(
                    Fraction(min(eps, k - eps), k) <= Fraction(1, P) + Fraction(P, k), (N, k, i)
                )
                require(abs(p - H / d) <= N * N + 1 and s1 > 0, (N, k, i, p, d))
                require(
                    H * abs((r1 * (k - r1 + s1)) - (r * (k - r + s))) <= 12 * k * k // N,
                    (N, k, i),
                )
                T["dyadic rotations"] += 1


if __name__ == "__main__":
    arithmetic()
    slopes()
    equal()
    for k in range(3, 15):
        for r in range(2, k):
            for s in range(1, min(k - r, r - 1) + 1):
                unequal(k, r, s)
    rotation()
    print("All checks passed.")
    for name, value in sorted(T.items()):
        print(name, value)
