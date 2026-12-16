"""Independent virial test checks, no field model assumed."""
from fractions import Fraction as Q
from math import atan,exp,pi


def transform(b,t):
    return [[sum(b[i][k]*t[k][l]*b[j][l] for k in range(4) for l in range(4))
             for j in range(4)] for i in range(4)]


def norm2(t):
    return sum(x*x for row in t for x in row)


def boost():
    passed = 0
    wrong = 0
    for a in (Q(3,2),Q(2),Q(5),Q(71,5)):
        c = (a+1/a)/2
        s = (a-1/a)/2
        b = [[c,s,0,0],[s,c,0,0],[0,0,1,0],[0,0,0,1]]
        assert c*c-s*s == 1
        for p in ((1,1,0,0),(1,-1,0,0),(5,3,4,0),(5,0,3,4)):
            t = [[x*y for x in p] for y in p]
            for k in (1,2,3):
                t0 = [r[:] for r in t]
                if k>1:
                    t0 = [[0]*4 for _ in range(4)]
                    t0[k][k] = 1
                    t0[1][1] = -1
                u = transform(b,t0)
                assert norm2(u) <= a**4*norm2(t0) <= 16*c**4*norm2(t0)
                if k==1 and p==(1,1,0,0):
                    assert norm2(u)==a**4*norm2(t0)
                wrong += norm2(u)>a**2*norm2(t0)
                passed += 1
    print("Rank-two norms",passed,"one-power failures",wrong)


def continuation():
    for n in range(481):
        u = n/160
        barrier = exp(-pi*u)
        harmonic = (4/pi)*atan(barrier)
        assert harmonic+1e-15 >= barrier
    print("481 half-strip checks; terminal barrier",exp(-3*pi))
    count = 0
    for h in (4,5,11,90):
        for k in range(150):
            r = 2*h+k
            assert 4*((r-1)**2-(r-h)**2) >= r*h
            count += 1
    print("Exterior geometry",count)


def sampling():
    # Exact symmetric discrete bump for the degree-two quadrature controls.
    for b in (10,71,10000):
        for p in (Q(3,19), Q(37,2)):
            for initial in (-13,0,19):
                def j(x):
                    return initial + 7*x + p*x*x
                bump = [(Q(-1,16),Q(1,6)),(Q(0),Q(2,3)),(Q(1,16),Q(1,6))]
                got = (b-1)**2*p + sum(w*(j(x)-(j(x-b)+j(x+b))/2) for x,w in bump)
                assert got == (1-2*b)*p
    print("18 time-profile controls")


if __name__ == "__main__":
    boost()
    continuation()
    sampling()
