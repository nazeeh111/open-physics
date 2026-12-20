#!/usr/bin/env python3
"""Finite controls for Euclidean time samples for a signed thermal rate.

Small polynomial and transfer tests use exact rational arithmetic.
The conservative large-degree prescription is checked by groups
and bounds, without materializing an exponentially long polynomial.
No interacting Yang--Mills rate is computed.
"""
from fractions import Fraction as Q
from math import ceil, exp, expm1, log, log2, pi, sqrt, cos, sin, cosh, sinh, atan
from cmath import atan as catan, exp as cexp
from random import Random


def add(p, q):
    a = [Q(0)]*max(len(p), len(q))
    for i, x in enumerate(p):
        a[i] += x
    for i, x in enumerate(q):
        a[i] += x
    return a


def scale(p, x):
    return [a*x for a in p]


def mul(p, q):
    a = [Q(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            a[i+j] += x*y
    return a


def evaluate(p, x):
    u = Q(0)
    for a in reversed(p):
        u = a+x*u
    return u


def cheb(p, n):
    a, b = [Q(1)], p
    for _ in range(n):
        a, b = b, add(scale(mul(p, b), 2), scale(a, -1))
    return a


def factors(radii, d=Q(1)):
    Y = [1/d, -1/d]
    p = [Q(1)]
    for r, D, n in radii:
        f = add([Q(1)+2*D*D/(r*r-D*D)],
                scale(mul(Y, Y), -2/(r*r-D*D)))
        g = cheb(f, n)
        assert evaluate(g, 1) > 1
        p = mul(p, scale(g, 1/evaluate(g, 1)))
    assert evaluate(p, 1) == 1
    return p


def signed_moments():
    # Energies in units of log 2. Exercise the coefficient expansion
    # at small degrees, independently of the asymptotic tail budget.
    P, t, T = 128, 1, 3
    L = P//2-2*t
    p = factors([(Q(2), Q(1, 4), 1), (Q(4), Q(1, 2), 2),
                 (Q(8), Q(1, 3), 3)])
    h = mul(p, p)
    assert L+len(h)-1 < 2*L
    a = [c*Q(2)**((L+j)*T) for j, c in enumerate(h)]
    assert any(x < 0 for x in a)
    entries = [(k, Q(2*k+3, 17)) for k in range(1, 8)]
    data = entries+[(-x, w*Q(2)**(-2*L*x)) for x, w in entries]
    mass = sum(w for x, w in data)

    def moment(s):
        return sum(w*Q(2)**(-s*x) for x, w in data)/mass

    assert moment(0) == moment(2*L) == 1
    assert moment(L-19) == moment(L+19)
    sampled = sum(c*moment(L+j) for j, c in enumerate(a))
    direct = sum(w*Q(2)**(-L*(x-T))*evaluate(p, Q(2)**(T-x))**2
                 for x, w in data)/mass
    assert sampled == direct > 0
    # A reversal without the prescribed exponential weight fails.
    wrong = sum(w*Q(2)**(-2*L*x) for x, w in entries)
    wrong += sum(w*Q(2)**(2*L*x) for x, w in entries)
    assert wrong > 2*sum(w for x, w in entries)
    print("Signed moment expansion and reversal, distinct lags", len(h))


def scale_budget():
    c = Q(1, 8192)
    trials = 0
    for T, H, delta in [(Q(1), Q(1, 4), Q(1, 8)),
                        (Q(1, 8), Q(1, 128), Q(1, 64)),
                        (Q(2), Q(7, 3), Q(1, 12))]:
        R0 = 32*(1+T+H+delta)
        groups = []
        r = delta
        while r <= R0/2:
            groups.append((r/4, ceil(4/c)))
            r *= 2
        extra = ceil(8*H/(c*delta))
        J = sum(m for _, m in groups)+extra
        assert 2*c*extra*(delta/4) >= 4*H
        for D, count in groups:
            assert 2*c*count*D >= 8*D
            assert D <= R0/8
            trials += 1
        # d=1/(16 R*) gives the stated upper bound on lag extent.
        assert 8*c/16 <= Q(1, 256)
        # Verify the exact geometric series bounding total degree.
        assert 4*c*(2**J-1) < 8*c*2**(J-1)
        print("Resolution", delta, "requested rate", H, "Chebyshev factors", J)
    print("Central interval groups with exact scale budget", trials)


def tails():
    tests = 0
    c = 1/8192
    for m in (1, 5, 12, 25):
        levels = [100*(2**l) for l in range(m)]
        d = 1/(16*levels[-1])
        for y in [a*2**b for a in (-1.25, -1, 1, 1.25) for b in range(-4, 40)]:
            w = -d*y
            logabsY = (w if w > 40 else log(abs(expm1(w))))-log(d)
            raw = sum(2*c*r*(log(6)+2*(logabsY-log(r)))
                      for r in levels if log(r) <= logabsY)
            assert raw <= 50*c*abs(y) <= abs(y)/128
            if abs(y) >= 50:
                # T=1, H=1, L/P=1/4 is the least favorable large period.
                bias = -y/4 if y > 0 else (y+2)/4
                assert raw+bias <= -abs(y)/8 <= -2
            tests += 1
    print("Two signed tails across scales", tests)


def solve(rows, rhs):
    aug = [list(row)+[target] for row, target in zip(rows, rhs)]
    for i in range(len(aug)):
        pivot = next(j for j in range(i, len(aug)) if aug[j][i])
        aug[i], aug[pivot] = aug[pivot], aug[i]
        aug[i] = [x/aug[i][i] for x in aug[i]]
        for j in range(len(aug)):
            if j != i:
                aug[j] = [x-aug[j][i]*y for x, y in zip(aug[j], aug[i])]
    return [row[-1] for row in aug]


def indistinguishable():
    # Build the two positive traces at a genuine spatial momentum grid
    # frequency with rational Boltzmann factors and an identical anchor.
    T, P, t0, K = 5, 64, 1, 11
    L = P//2-2*t0
    points = [1, 2, 3, 4]
    times = [0, 2, 7, 15]
    unit = 2*pi/P
    k = round(K*log(2)/unit)
    inputs = {x: ceil((K-x)/2) for x in points+[T]}
    for x in inputs:
        p = round(-inputs[x]*log(2)/unit)
        assert abs(p)*unit <= (inputs[x]+1)*log(2)
        assert abs(p+k)*unit <= (inputs[x]+x+1)*log(2)

    def response(x, s):
        w = Q(2)**(-P*(inputs[x]+1)-2*t0*x)
        return w*(Q(2)**(-s*x)+Q(2)**(-(2*L-s)*x))

    rows = [[response(x, s) for x in points] for s in times]
    a = solve(rows, [response(T, s) for s in times])
    norm = max(1, sum(abs(c) for c in a))
    plus = {x: max(0, -c)/norm for x, c in zip(points, a)}
    minus = {x: max(0, c)/norm for x, c in zip(points, a)}
    plus[T], minus[T] = 1/norm, Q(0)
    for A in [plus, minus]:
        assert all(0 <= w <= 1 for w in A.values())
        assert any(w > 0 for w in A.values())
    assert plus[T] > 0 == minus[T]

    def data(A, s):
        # The two returned entries are the zero and cosine coefficients.
        anchor = Q(2)**(-(2*t0+s))+Q(2)**(-(P-2*t0-s))
        return anchor, 2*sum(w*response(x, s) for x, w in A.items())

    for s in times:
        assert data(plus, s) == data(minus, s)
        assert data(plus, 2*L-s) == data(minus, 2*L-s)
    assert data(plus, 1) != data(minus, 1)
    print("Two positive traces match at lags", times, "and reversals, differ at 1")


def barriers():
    for V in (1, 3, 9):
        for z in [u+1j*v for u in (-1.5, -0.4, 0, 0.8, 1.5)
                  for v in (-V, -V/2, 0, V/2, V)]:
            u, v = z.real, z.imag
            H1 = 2/pi*(u*sin(u)*cosh(v)+cos(u)*(V*cosh(v)-v*sinh(v)))
            H3 = 4/pi*(catan(cexp(-V+1j*z))+catan(cexp(-V-1j*z))).real
            assert H1 >= 0 and H3 >= 0
            if abs(v) == V:
                assert H3 >= 1-1e-12
            if z == 0:
                assert H3 <= 8/pi*exp(-V)
    rng = Random(521)
    for _ in range(100):
        n = rng.randint(1, 100)
        V = 1+rng.random()*20
        Pdelta = 10**rng.uniform(-4, 4)
        rhs = (4/pi*Pdelta*V+8/pi*exp(-V)*(8*n+12*Pdelta*cosh(V)))/(1-2/8)
        assert rhs <= 64*(Pdelta*(V+1)+n*exp(-V))
    for ratio in (32, 35, 40, 64, 100, 1000):
        V = ratio/4
        # Divide the precision bound by PH, including log(2)/(PH)<=1/8.
        base = -2+1/8+2*V/(pi*ratio)
        allowance = 8/pi*(1/4+2*exp(-V)+exp(-V)*cosh(V)/ratio)
        assert base+allowance < -1/ratio
    print("Rectangle majorants, interpolation budget and precision lower bound")


if __name__ == "__main__":
    signed_moments()
    scale_budget()
    tails()
    indistinguishable()
    barriers()
