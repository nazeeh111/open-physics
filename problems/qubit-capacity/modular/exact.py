"""Exact local Pauli identities, degree thresholds and rational log enclosures."""
from fractions import Fraction as F
from itertools import product
from math import comb

T = F(10127, 15000)


def pauli(*labels):
    """Return label and exponent of i for a product of I,X,Y,Z."""
    a, phase = 0, 0
    for b in labels:
        if a and b and a != b:
            phase += 1 if (a, b) in ((1, 2), (2, 3), (3, 1)) else -1
        a ^= b
    return a, phase % 4


def gram(p, i, j, lifted):
    """Coefficient relative to the ordered matrix U_i U_j."""
    label, phase = pauli(i, j)
    s = F(0)
    for g in range(4):
        k, angle = pauli(g, i, j, g)
        assert k == label and (angle - phase) % 2 == 0
        weight = p[g ^ i]*p[g ^ j]/p[g] if lifted else p[g]
        s += weight if angle == phase else -weight
    return s


def local(t):
    a, b = (1+3*t)/4, (1-t)/4
    p = (a, b, b, b)
    r, R = a/b, (1+t)/(1-t)
    D, E = b*b/a+a*a/b+2*b, 2*a-b-b*b/a
    for i, j in product(range(4), repeat=2):
        same, cross = i == j, i*j != 0 and i != j
        assert gram(p, i, j, False) == (1 if same else t)
        sign = -1 if cross else 1
        assert sign*gram(p, j, i, False) == (1 if same else -t if cross else t)
        want = (D if i else 1) if same else E if cross else t
        assert sign*gram(p, j, i, True) == want
    # Omitting coefficient transposition must change a cross block.
    assert gram(p, 1, 2, True) != E
    assert 1-t > 0 and 1+2*t-3*t*t > 0
    assert (1+t)/(1-t) == R
    assert (1-2*t-3*t*t)/(1+2*t-3*t*t) == R*(1-3*t)/(1+3*t)
    k4 = ((r-1)**2+2+2/r)/4
    k2 = (r*r+4*r+18-4/r-3/r**2)/16
    assert (D-E)/(1-t) == k4 > 0
    assert (D+2*E-3*t*t)/(1+2*t-3*t*t) == k2 > 0
    return R, max(F(1), k4, k2)


def example():
    t, s = F(4, 5), F(1, 20)
    p, q = (1+t)/2, (1-t)/2
    u, v = (1-s)*p*p+s*q*q, (1-s)*q*q+s*p*p
    c2 = t**4*s*(1-s)
    mu = 2*t*(1-2*s)
    assert (u, v, c2, mu) == (F(77, 100), F(1, 20), F(304, 15625), F(36, 25))
    P = 4*(u+v)-mu**2
    assert P == F(754, 625)
    # Direct contraction of the corner block and the two diagonal entries.
    l, r = 2-mu, -2-mu
    corner = ((u*u+c2)*v*l*l+(v*v+c2)*u*r*r-2*c2*(u+v)*l*r)/(u*v-c2)
    ratio = (corner+2*p*q*mu*mu)/P
    assert ratio == 1+16*c2*(u+v)/(P*(u*v-c2)) == F(21737297, 1794897) > p/q
    print("Two-site positive moment ratio", ratio, "exceeds the ordered-moment base", p/q)


def thresholds(R, K):
    def approx(n, eps):
        # (1-2e)^2-1/4 <= (1+sqrt(K^n))^2 e, with no rounded square roots.
        rem = ((1-2*eps)**2-F(1, 4))/eps-1-K**n
        return rem <= 0 or rem**2 <= 4*K**n

    def axes(n, eps):
        return (1-2*eps)**2 <= R**n*eps

    one = [3, 5, 8, 10, 12, 15, 17, 20, 22, 24, 27, 29]
    two = [5, 9, 13, 17, 22, 26, 30, 34, 38, 43, 47, 51]
    for j, (a, b) in enumerate(zip(one, two), 1):
        eps = F(1, 10**(3*j))
        for check, d in [(approx, a), (axes, b)]:
            assert check(d, eps) and not check(d-1, eps)
    print("Figure thresholds", one, two)
    z = (1+3*T)/2
    assert z == F(15127, 10000) and (F(2648, 1000)-z)**2 > z*z-1


def log_small(x, terms=24):
    """Enclose ln x by the atanh series and a geometric tail."""
    assert 1 <= x <= 2
    w = (x-1)/(x+1)
    lo = sum(2*w**(2*j+1)/(2*j+1) for j in range(terms))
    hi = lo+2*w**(2*terms+1)/((2*terms+1)*(1-w*w))
    return lo, hi


def log_pos(x):
    assert x >= 1
    k = 0
    while x > 2:
        x /= 2
        k += 1
    a, b = log_small(F(2))
    c, d = log_small(x)
    return k*a+c, k*b+d


def tilted(R):
    h = (3*T-1)/(3*T+1)
    lr, ur = log_pos(R)
    for strong, row in [(False, [211702, 30808, 4295, 633, 98]),
                        (True, [314524, 200040, 139386, 105432])]:
        for d, val in enumerate(row, 1):
            A = 2 if strong else 1+h*R**d
            lo, hi = log_pos(1/(1-(1-R**-d)/A))
            assert F(val, 10**6) <= lo/(d*ur) <= hi/(d*lr) < F(val+1, 10**6)
    ls, us = log_pos((1+T)/(2*T*T))
    assert F(37094465, 10**8) < ls/ur <= us/lr < F(37094466, 10**8)
    A = 2*T/((1-T)*(1+2*T))
    assert 1-(1-1/R)/A == 2*T*T/(1+T)
    print("Tilted-moment table and degree-one endpoint enclosed")


def majority():
    for t in [F(2, 3), T]:
        p, q = (1+t)/2, (1-t)/2
        assert p*p > 4*p*q
        for n in [1, 3, 5, 7]:
            energy = 0
            for word in product(range(2), repeat=n):
                k = sum(word)
                weight = (p**k*q**(n-k)+p**(n-k)*q**k)/2
                for bit in word:
                    if (2*k < n) != (2*(k+1-2*bit) < n):
                        energy += 2*weight
            assert energy == 2*n*comb(n-1, n//2)*(p*q)**(n//2)
    # h_2(.1)+.1 log_2(3)<1, raised to the tenth power.
    assert 3*10**10 < 2**10*9**9


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for t in [F(1, 8), F(1, 3), F(1, 2), F(2, 3), F(4, 5), F(9, 10)]:
        local(t)
    R, K = local(T)
    assert R == F(25127, 4873) and K == F(19213067743979, 1077623080149)
    assert 9 < (1+3*T)/(1-T) < F(28, 3)
    assert (F(25, 3)**2+2+F(2, 9))/4 < 18
    assert (F(28, 3)**2+4*F(28, 3)+18)/16 < 9
    assert int(R*10**8) == 515637184 and int(K*10**8) == 1782911678
    print("Target R and K", R, K)
    example()
    thresholds(R, K)
    tilted(R)
    majority()
    print("All exact identities, thresholds and negative controls passed.")


if __name__ == "__main__":
    main()
