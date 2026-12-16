"""Exact scale-interpolation, projection and periodic-distance controls."""
from fractions import Fraction as Q


def interpolation():
    n = 0
    for d in range(3, 65):
        for delta in (Q(1, 8), Q(-1, 8)):
            p = Q(d, 2)+delta
            q = d*p/(d-p)
            a = 1/(1+1/q-1/p)
            assert a == Q(d, d-1) < Q(d-1, d-2)
            assert d-q+(2*p-d)*(q-p)/p == d-2*p
            for direction in (-1, 1):
                r = q+direction*Q(1, 4*d)
                ar = 1/(1+1/r-1/p)
                assert 1 <= ar < Q(d-1, d-2)
                assert -r-q*(1-r/q) == -q
                n += 1
    return n


def phi(t):
    return t+8*t*t


def contraction():
    for k in range(101):
        t = Q(k, 1000)
        y = t/2+t*t
        assert 0 <= y <= Q(1, 10)
        assert phi(t)/2-phi(y) == t*t*(1-8*t-8*t*t) >= 0
        for v in range(11):
            u = y+Q(v, 1000)
            assert phi(u) <= phi(t)/2+3*Q(v, 1000)
    assert phi(Q(1, 2))/2 < phi(Q(1, 2)/2+Q(1, 2)**2)
    return 1111


def kernel():
    n = 0
    for e in range(1, 10):
        H = 2**e
        for r in range(H//2+1):
            mass = sum(Q(1, 2**i) for i in range(e+1) if r <= 42*2**i)
            assert mass*(1+r) <= 86
            n += 1
    return n


if __name__ == "__main__":
    print(f"{interpolation()} exponents, {contraction()} local scalar tests, "
          f"{kernel()} periodic distances")
