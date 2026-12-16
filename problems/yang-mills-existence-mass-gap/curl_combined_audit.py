"""Independent algebra and scalar estimates for curl-weight.tex."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import cos, exp, factorial, log, pi, sqrt


def spin():
    # The longitudinal part of the spatial boost cancels in a curl.
    # The remaining coefficient for D_ij is p tensor (p_i e_j-p_j e_i)/m.
    n = 0
    for p in product(range(-2, 3), repeat=3):
        if not any(p):
            continue
        for m in [Q(1, 7), Q(1), Q(7, 3)]:
            sym = skew = 0
            for i, j in combinations(range(3), 2):
                w = [p[i]*(a == j)-p[j]*(a == i) for a in range(3)]
                f = [[x*y/m for y in w] for x in p]
                tr = sum(f[a][a] for a in range(3))
                assert tr == 0
                for a, b in product(range(3), repeat=2):
                    sym += ((f[a][b]+f[b][a])/2 - tr*(a == b)/3)**2
                    skew += ((f[a][b]-f[b][a])/2)**2
            assert sym == sum(x*x for x in p)**2/m**2
            # A nonsymmetric rest tensor would introduce a second channel.
            assert skew == sym and skew > 0
            n += 1
    print("Normalized curl projector and skew control checked", n)


def beta_integer(n, a):
    out = Q(1)
    for k in range(n):
        out *= Q(k+1, 1)/(a+k)
    return out/n


def scalar_checks():
    assert beta_integer(6, 6) == Q(1, 2772)
    assert beta_integer(3, Q(7, 2))/2 == Q(8, 693)
    assert beta_integer(2, Q(7, 2))*beta_integer(10, 2) == Q(2, 3465)
    assert exp(-5/4)*cos(1/8)**2 > 1/10
    assert 128*pi/5 < 2**7
    assert 2**77*(32**2+1)*Q(1, 2**93) < Q(32, 2**10)
    assert 52*4*2**(-10) < 1/4
    assert 2**0.5 > 1+2/5 and 14 > 20*log(2)
    assert exp(2*sqrt(2)) < 32
    for l, j in product(range(25), range(100)):
        z = 4*sqrt(j+3)-(2/5)*sqrt(2**14 * 4**l * (2**(-l-1)+j))
        assert z <= -29*sqrt(j+1)-14*l
    print("Beta integrals, cutoffs and 2500 band estimates checked")


def endpoint_tests():
    # A finite inverse-square moment does not pay for v=u in the log average.
    for n in (32, 64, 128, 256):
        u, b0 = Q(1, 2**n), Q(1, 2)
        sig = u/2
        rho = sig**2/n**2
        tail = lambda v: rho/sig**3 * (sig**2/2) * (1/v**2-1/b0**2)
        assert tail(u) > 1000
        assert tail(Q(1, 2**(n//2))) < Q(1, 4*n*n)
    # Upper tail for a_R = 12 log(R)/R, t0=1.
    for k in (2, 4, 8, 16):
        r = exp(k)
        z = 12*log(r)
        # Integral from R to infinity of t^9 (1 + a_R t) exp(-a_R t).
        term = lambda d: factorial(d)*sum(z**j/factorial(j) for j in range(d+1))
        exact = (r/z)**10*exp(-z)*(term(9)+term(10))
        assert exact < 4/r**2
        assert 1/(2*(Q(1, 4)+Q(1, 4))) == 1
    print("Tail examples and accelerated Abel cutoff checked")


if __name__ == "__main__":
    spin()
    scalar_checks()
    endpoint_tests()
