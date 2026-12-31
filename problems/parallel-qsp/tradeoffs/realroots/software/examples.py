"""Floating checks on real-rooted input polynomials, using Python 3.12+.

Locations and positive integer multiplicities represent the polynomials.
Maxima are found by bisection on each complementary interval, using the
strict decrease of the logarithmic derivative. This is a finite diagnostic.
"""
from collections import Counter
from math import acos, atanh, cos, exp, fsum, hypot, inf, log, log1p, pi
from random import Random


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def lognorm(t, m):
    roots = [(a, c) for a, c in zip(t, m, strict=True) if c]
    cuts = sorted({-1., 1., *(a for a, _ in roots if -1 < a < 1)})
    points = [-1., 1.]
    for low, high in zip(cuts, cuts[1:]):
        a, b = low, high
        for _ in range(70):
            x = (a+b)/2
            if x in (a, b):
                break
            if fsum(c/(x-r) for r, c in roots) > 0:
                a = x
            else:
                b = x
        points.append((a+b)/2)

    def value(x):
        if any(r == x for r, _ in roots):
            return -inf
        return fsum(c*log(abs(x-r)) for r, c in roots)

    return max(map(value, points)), points


def probes(t, m):
    lm, critical = lognorm(t, m)
    locations = sorted({*critical, *(a for a in t if abs(a) <= 1),
                        *(j/32 for j in range(-32, 33))})
    points = []
    for x in locations:
        d = [(x-r, c) for r, c in zip(t, m, strict=True)]

        def lifted(v):
            return fsum(c*log(hypot(s, v)) for s, c in d) - lm
        a, b = -64., 12.
        for _ in range(70):
            u = (a+b)/2
            if lifted(exp(u)) > 1:
                b = u
            else:
                a = u
        h = exp((a+b)/2)
        require(abs(lifted(h)-1) < 2e-5, "probe equation")
        points.append((x, h))
    return points, lm


def moments(z):
    if z < 1e-4:
        return z**2/3+z**4/30, 2*z**2/3+2*z**4/15
    if z == 1:
        return 2*log(2)-1, 1.
    F = ((1+z)**2*log1p(z)-(1-z)**2*log1p(-z))/(2*z)-1
    return F, 1+(z-1/z)*atanh(z)


def pressure(t, m, points, lm):
    tests = 0
    for x, h in points:
        d = 1-abs(x)
        if d < 4*h:
            continue
        for i in range(5):
            r = 2*h*(d/(2*h))**(i/4)
            means, rates, loss = [], [], []
            for a, c in zip(t, m, strict=True):
                s = abs(x-a)
                F, G = moments(min(r, s)/max(r, s))
                means.append(c*(2*log(max(r, s))+F))
                rates.append(c*(2-G if s <= r else G))
                loss.append(c*max(0., log(r/hypot(s, h))))
            J, rate = fsum(means)-2*lm, fsum(rates)
            require(rate-2*J >= -4-4*fsum(loss)-2e-5, "pressure increase")
            require(rate >= J-2e-5, "pressure monotonicity")
            tests += 1
    return tests


def chords(t, m, points):
    tests = 0
    for i, (x, h) in enumerate(points):
        for y, k in points[:i]:
            g = (x-y)/2
            if max(h, k) > 1e-4*g:
                continue
            d = [abs(r-(x+y)/2) for r in t]
            mass = fsum(c*g*g/(g*g+s*s) for s, c in zip(d, m, strict=True))
            count = sum(c for s, c in zip(d, m, strict=True) if s <= .99*g)
            require(count >= .01*mass, "low chord count")
            tests += 1
    return tests


def orient(t, m, points):
    """Initial orientation using sampled probes only, before corrections."""
    before = remaining = sum(m) % 2
    jumps = []
    for i, (a, c) in enumerate(zip(t, m, strict=True)):
        remaining = (remaining-c) % 2
        if remaining:
            p = (a+t[i+1])/2
            y, _ = min(points, key=lambda q: abs(q[0]-p)+1e4*q[1])
            after = 1 if y >= p else -1
        else:
            after = 0
        jumps.append(after-before)
        before = after
    return jumps


def cost(t, m, jumps):
    require(abs(sum(jumps)) <= 1, "balance")
    require(all(abs(s) <= c and (s+c) % 2 == 0
                for c, s in zip(m, jumps, strict=True)), "multiplicity")
    f = [(c+s)//2 for c, s in zip(m, jumps, strict=True)]
    g = [c-a for c, a in zip(m, f, strict=True)]
    value = lognorm(t, f)[0] + lognorm(t, g)[0] - lognorm(t, m)[0]
    require(value >= -2e-5, "factor norm product")
    return exp(value)


def geometric(J):
    roots, moves = Counter(), Counter()
    for i in range(4):
        def branch(u):
            angle = acos(u) if i % 2 == 0 else pi-acos(u)
            return round(cos((angle+i*pi)/4), 14)
        sign = (-1)**i
        roots[branch(0)] += 1
        for j in range(J+1):
            mult = 2*4**(J-j) if j else 4*4**J
            for b in (-1, 1):
                roots[branch(b*3.**(-j))] += mult
        moves[branch(0)] += sign
        moves[branch(3.**(-(J//2)))] -= 2*sign
        moves[branch(1)] += 2*sign
    t = sorted(roots)
    m = [roots[v] for v in t]
    require(sum(m) == 4*(1+4*(2*4**J+(4**J-1)//3)), "pullback degree")
    return t, m, [moves[v] for v in t]


def main():
    for n in [5, 6, 31, 32, 255, 256, 4095, 4096]:
        b = n**(1/(n-1))
        roots = [-1-2*n**(-3), (b-1)/(b+1)]
        expected = b**(n//2)
        observed = cost(roots, [1, n-1], [-1, 1-n % 2])
        require(abs(observed-expected) < 2e-8*expected, "exterior example")
        print(f"Exterior n={n:4d} cost={observed:.6f}")
    count_p, count_c = 0, 0
    for J in [4, 6, 8, 10, 12]:
        t, m, moved = geometric(J)
        points, lm = probes(t, m)
        alternating = []
        sign = 1
        for c in m:
            alternating.append(sign*(c % 2))
            if c % 2:
                sign = -sign
        a, b, c = (cost(t, m, s)
                   for s in (alternating, orient(t, m, points), moved))
        require(c < a, "transfer example")
        print(f"T4 J={J:2d} n={sum(m):9d} alternating={a:.6f}"
              f" initial={b:.6f} transfer={c:.6f}")
        count_p += pressure(t, m, points, lm)
        count_c += chords(t, m, points)
    for case in range(11):
        rng = Random(400+case)
        t = sorted(rng.uniform(-2., 2.) for _ in range(50))
        m = [rng.randint(1, 79) for _ in t]
        if case == 10:
            t = sorted(cos(pi*(i+.5)/256) for i in range(256))
            m = [1]*256
        points, lm = probes(t, m)
        count_p += pressure(t, m, points, lm)
        count_c += chords(t, m, points)
        cost(t, m, orient(t, m, points))
    require(count_p and count_c, "nonempty test set")
    print("Pressure radii", count_p, "low chords", count_c)


if __name__ == "__main__":
    main()
