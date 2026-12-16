"""Exact checks for ordering, contour costs and the strengthened scale test."""
from fractions import Fraction as Q
from itertools import product

idx = range(3)
energies = (0,1,3)


def heat(k):
    # Time in units of log 2. Negative k is inverse heat.
    return [[Q(2)**(-k*e) if i==j else Q(0) for j in idx]
            for i,e in enumerate(energies)]


def mul(A,B):
    return [[sum(A[i][k]*B[k][j] for k in idx) for j in idx] for i in idx]


def compose(*args):
    v = args[0]
    for a in args[1:]:
        v = mul(v,a)
    return v


def check_order():
    r=64
    X = [[0,1,2],[1,0,0],[2,0,1]]
    Y = [[0,0,1],[0,1,1],[1,1,0]]
    for s in (-3,-2,-1,1,2,3):
        # Slab with the two mixed Wick factors divided out.
        ordered = (compose(heat(r),Y,heat(s),X,heat(r-s)) if s>0
                   else compose(heat(r+s),X,heat(-s),Y,heat(r)))
        kplus = lambda t: compose(Y,heat(t),X,heat(-t))
        kminus = lambda t: compose(heat(t),X,heat(-t),Y)
        direct = compose(heat(-r),ordered,heat(-r))
        assert direct == (kplus(s) if s>0 else kminus(s))
        assert direct != (kminus(-s) if s>0 else kplus(-s))
    # (t + i sign sigma) shift of f_T(t) exp(i Delta t).
    # Verify cancellation of the real exponent after Fourier integration.
    for T,sigma,delta in product((Q(1,2),Q(3),Q(12)), (Q(-3),Q(-1,2),Q(1,2),Q(3)), range(-8,9)):
        x = sigma*sigma/T**2-delta*sigma-T**2*(delta-2*sigma/T**2)**2/4
        assert x == -T**2*delta**2/4
    print("6 signed ordered slabs and 204 shifted Gaussian exponents passed")
    print("Reversed imaginary-time assignment failed the noncommuting controls")


def check_constants():
    # e < 11/4, pi < 22/7 and sqrt(2) < 3/2.
    e,pi=Q(11,4),Q(22,7)
    assert 3*e**9 + 8*e < 2**16
    assert e**4 < 64
    assert Q(1,8)-2*(Q(1,128)+Q(1,32))>Q(1,32)
    assert Q(7,16)*Q(2,3)>Q(2,8)
    assert 8*pi*2**16*Q(6,4**4) < 2**21
    assert 2*pi+1<2**7
    assert Q(4,3)*pi**2 * Q(68,100)**4 < 3
    la=Q(6,5)
    tau=4/(la**2-la**(-2))
    assert la**8*(1+tau**2) < 12**2
    assert 3*5**8*12*Q(1,2**24)<Q(27,32)
    assert Q(27,32)**5 < Q(1,2)
    assert 2**10//5 > 144
    assert 5**10*la < 2**24
    for l in range(48):
        # Physical h=a=1 for dimensionless quantities.
        b,d=1+Q(1,2**(l+1)),1+Q(1,2**l)
        T2=2**(12+3*l)
        R=2**16*T2
        g=d-b
        sig=g*T2/2
        assert sig>=2 and g*g*T2/4==256*2**l
        assert sig**2/T2-sig*g+2*(b+d)<=8-256*2**l
        assert R//8192 >=8
        assert R//4096 - 2*b>=8
        # e > 2 and the exponents below are all negative.
        assert 8-256*2**l <= -24*l
        assert 21-4*R <= -24*l
        for shift in (0,7):
            delta=Q(1,2**(144-shift))
            ml=64*delta*Q(1,2**(12*l))
            bound=2**(119+12*l)*(ml**2+delta**2*Q(1,2**(24*l)))
            assert (bound<=ml*Q(1,2**12)) == (shift==0)
    print("48 rational recurrence steps passed with heat 2^-144")
    print("Relaxing to 2^-137 fails the displayed induction")


if __name__ == "__main__":
    check_order()
    check_constants()
