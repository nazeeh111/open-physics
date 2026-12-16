"""Exact split-plane and contour controls. Uses the earlier-on-left slab convention."""
from fractions import Fraction as F
from itertools import product
from math import exp, sqrt


def operator_orientation():
    # H=diag(0,1,2)*log(2), so all integer-time heats are rational.
    # Use two noncommuting, symmetric point forms, tested on the full space.
    n = 3
    A = [[0,1,0],[1,2,1],[0,1,1]]
    B = [[0,2,3],[2,1,1],[3,1,2]]

    def heat(x):
        return [[F(2)**(-x*i) if i==j else F(0) for j in range(n)] for i in range(n)]

    def compose(*mats):
        first, *tail = mats
        for second in tail:
            first = [[sum(first[i][k]*second[k][j] for k in range(n))
                      for j in range(n)] for i in range(n)]
        return first

    r = 128
    tests = 0
    for t in list(range(-7,0))+list(range(1,8)):
        # Euclidean insertion A at t, B at 0, with two Wick factors removed.
        if t < 0:
            slab = compose(heat(r+t),A,heat(-t),B,heat(r))
        else:
            slab = compose(heat(r),B,heat(t),A,heat(r-t))
        expected = compose(heat(-r), slab, heat(-r))
        def continued(s):
            # At z=i*s use K_+ when s>0, K_- otherwise.
            if s > 0:
                return compose(B,heat(s),A,heat(-s))
            return compose(heat(s),A,heat(-s),B)
        assert expected == continued(t)
        assert expected != continued(-t)
        tests += 1
    print(f"Earlier-on-left connection matches z=+is in {tests} cases and rejects z=-is in all")


def geometry():
    tested = 0
    for k in range(401):
        a = F(k, 1000)
        p_sq = F(67,100)**2-a*a
        c = 1-a
        assert p_sq >= F(2889,10000)
        for sign, other in product([-1,1], repeat=2):
            proj = sorted([0,1,2,3])
            assert all((b-t)**2 >= F(4,25)*(1+1/p_sq) for t,b in zip(proj,proj[1:]))
            proj = sorted([sign*a,sign*a+c,2+other*a,2+other*a+c])
            assert all((b-t)**2 >= F(4,25)*(1+c*c/p_sq) for t,b in zip(proj,proj[1:]))
            tested += 1
    # The displaced holes in the doubled product lie inside a common tilted interval.
    for s,t,u,v in product([F(-1,16), F(1,16)],repeat=4):
        points = [0,F(1,2)+s,1,F(3,2)+t,2,F(5,2)+u,3,F(7,2)+v]
        assert min(y-x for x,y in zip(points,points[1:])) == F(7,16)
        assert F(7,16)/F(3,2) > F(1,4)
        assert F(1,8)-2*F(5,128) > F(1,32)
    print(f"Verified split reflection in {tested} cases and all 16 analytic-cell sign choices")


def constants():
    lam = F(6,5)
    tau = 4/(lam**2-lam**(-2))
    assert lam**8*(1+tau**2)<144
    assert F(4,3)*F(22,7)**2*F(68,100)**4<3
    assert F(3*5**8*12,2**24)<F(27,32)
    assert F(27,32)**(2**10) < F(1,2**144)
    assert lam*5**10<2**24
    assert 2*sqrt(2)*exp(9)+8*exp(1) < 2**16
    assert 2**119*(4096+1)*F(1,2**144) < F(64,2**12)
    for l in range(65):
        # h=1, g=2^{-l-1}, T^2=2^{12+3l}.
        g = F(1, 2**(l+1))
        t2 = 2**(12+3*l)
        radius = 2**(28+3*l)
        assert radius == 2**16*t2
        assert radius**2 >= 8*radius*8192*t2
        assert g*t2/2 >= 2
        assert g*g*t2/4 == 256*2**l
        assert g*g*t2/4-8 >= 24*l
        assert 4*radius>=21+24*l
    print("Angular, heat and Gaussian recurrence constants passed at 65 consecutive scales")


if __name__ == "__main__":
    operator_orientation()
    geometry()
    constants()
