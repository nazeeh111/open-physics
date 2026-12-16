"""Finite controls for Thermal pressure at a positive spectral threshold.

Rational amplitude and prefix controls are exact. Entropy and wave-packet
bounds in finite models below are numerical checks, not regulator evidence.
"""
from fractions import Fraction as F
from itertools import product
from math import log, exp, sqrt


def clips():
    # Three phases with different packet weights. The final direction in
    # each is orthogonal to the vacuum. The polar map sends each occupied
    # vacuum exactly to its own unit direction.
    count = 0
    weights = [F(0), F(1, 16), F(1), F(25), F(100)]
    for a,b,c in product(weights, repeat=3):
        pis = (F(1, 2), F(1, 3), F(1, 6))
        w = (a,b,c)
        avg = sum(q*p for q,p in zip(w,pis))
        error = sum((q-avg)**2*p for q,p in zip(w,pis))
        assert (error == 0) == (a == b == c)
        for threshold in (F(1, 8), F(2), F(50)):
            occupied = tuple(q >= threshold for q in w)
            b0 = sum(p for p,yes in zip(pis,occupied) if yes)
            # F(v)=4v/(1+v)^2 equals 1 at the initial value after the swap,
            # and remains zero on the unchanged directions.
            response = sum(p * F(4*int(yes), (1+int(yes))**2)
                           for p,yes in zip(pis,occupied))
            assert b0 == response
            count += 1
    return count


def H(p):
    return -p*log(p)-(1-p)*log(1-p) if 0 < p < 1 else 0.


def prefix():
    # Bits flip independent two-level registers. On sites i,i+1 take
    # F=|10><10|+ (|01>+|11>)(<01|+<11|)/2. Adjacent F do not commute.
    def effect(i, word):
        a,b = word[i:i+2]
        if b == 0:
            return {word:F(a)}
        flipped = word[:i]+(1-a,)+word[i+1:]
        return {word:F(1,2), flipped:F(1,2)}

    def pair(i,j,w):
        out = {}
        for u,s in effect(j,w).items():
            for v,t in effect(i,u).items():
                out[v] = out.get(v,0)+s*t
        return {v:t for v,t in out.items() if t}

    assert any(pair(0,1,w) != pair(1,0,w) for w in product((0,1),repeat=3))
    for u in product((0,1), repeat=3):
        assert pair(0,0,u) == {v:t for v,t in effect(0,u).items() if t}

    tests = 0
    for n in range(2, 70):
        p = F(1, 2**n)
        q = tuple((1-p)*effect(0,(b,0))[(b,0)]
                  +p*effect(0,(b,1))[(b,1)] for b in (0,1))
        assert q == (p/2, 1-p/2)
        r = q[0]*(1-p)+q[1]*p
        assert r <= 2*p
        info = H(float(r))-float(1-p)*H(float(q[0]))-float(p)*H(float(q[1]))
        assert info >= float(p)*(log(1/p)-3)
        tests += 1
    return tests


def budgets():
    for j in range(1, 1025):
        a = F(j,32)
        # Exponent from summing all midpoint errors in the mixed proof.
        cap = 4*a+40
        rank = 4*cap+4*a+40
        assert F(a-cap, 2) < -10
        assert F(2*cap+a-rank, 2) < -10
    for r in range(2, 300):
        p = F(1,r)
        for w in (F(1,4),F(1,2),F(1)):
            # Threshold response against an energy charge in one unit block.
            assert (w-p/4)*(r+20)-w*r-1 >= 0
    return 1024+298*3


def dispersion():
    count = 0
    for r,m,i in product((4,10,40,100),(1,2,5),range(1,32)):
        p = i/r
        en = sqrt(m*m+p*p)
        assert en-m <= p*p/(2*m)+1e-14
        assert abs(en-m-p*p/(en+m)) < 1e-12
        count += 1
    return count


if __name__ == "__main__":
    print("Mixed clips", clips())
    print("Noncommuting prefix tests", prefix())
    print("Amplitude and energy budgets", budgets())
    print("Shell dispersion", dispersion())
