"""Exact shape and iteration controls for the positive-width cylinder bound."""
from fractions import Fraction as Q
from itertools import product


def affine(k, t):
    return k+t-2*k*t


def test():
    steps = cap = unscaled = chain = 0
    for numerator, den, k in product(range(1,25), range(2,26), (2,3,7,12)):
        if numerator >= den:
            continue
        b = Q(numerator,den)
        t = b
        m = 0
        while t > Q(1,2):
            nxt = 2*t-1
            assert 0 < nxt < t
            assert affine(k,nxt)+affine(k,2*t-nxt) == 2*affine(k,t)
            assert 1-nxt == 2*(1-t)
            t = nxt
            m += 1
            steps += 1
        assert m <= den.bit_length()
        assert affine(k,0)+affine(k,2*t) == 2*affine(k,t)
        # A transfer profile with an activated branch only when both
        # arguments are large. At t=1 a one-step comparison can fail.
        profile = lambda u: max(affine(k,u), -k*u)
        cap += int(profile(0)+profile(2)>2*profile(1))
        chain += 1
    for p,v,s in product(range(4,85,4), range(2,25,2),range(3,41)):
        if v < p and v <= s <= p:
            secant = (Q(1,s)-Q(1,p))/(Q(1,v)-Q(1,p))
            assert 0 <= secant <= Q(v,s)
            unscaled += 1
    print(chain, "chains,", steps, "fractional steps,", cap,
          "endpoint hazards,", unscaled, "pressure secants")


if __name__ == "__main__":
    test()
