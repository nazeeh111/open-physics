"""Exact transition and sign controls, plus high-precision binary information.

Run with the Python standard library. Synthetic finite systems only.
Energies are integers times log 2. Gibbs weights are rational.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product


def decimal(x):
    return D(x.numerator)/D(x.denominator)


def entropy(x):
    if x in (0, 1):
        return D(0)
    p, q = decimal(x), decimal(1-x)
    return -p*p.ln()-q*q.ln()


def information(p, q0, q1):
    avg = (1-p)*q0+p*q1
    return entropy(avg)-decimal(1-p)*entropy(q0)-decimal(p)*entropy(q1)


def polynomial():
    good = bad = 0
    for a,b in product((F(1,8),F(1,4)),(F(1,2),F(3,4))):
        for j in range(257):
            u=F(j,32)
            val=(u-a)*(b-u)*(1+u)**2
            assert val <= 2*int(a<u<b)
            good+=1
            if u>1:
                # A nonnegative polynomial approximant with a small
                # upper bound on [0,1] can grow on negative transfers.
                assert u**8>1 and val<0
                bad+=1
    return good,bad


def thermal():
    count=failures=0
    for t,m,n,d in product((6,10,15,22),(1,2),(2,3),(25,60,150)):
        P=12*t
        # Disjoint transitions 0 -> m and 1 -> 1+n, of amplitudes 1/2,1.
        weights=[F(1,2**(P*j)) for j in (0,m,1,1+n)]
        Z=sum(weights)
        a,b,c,e=(x/Z for x in weights)
        W=a/4+c
        backward=b/4+e
        assert backward<=W*F(1,2**(P*min(m,n)))
        # The detector projects onto the ranges, at threshold below 1/4.
        # Exact operation exp(i lambda (B+B*)) with tan(lambda/4)=1/d.
        u=F(1,d)
        sinhalf=2*u/(1+u*u)
        coshalf=(1-u*u)/(1+u*u)
        sinfull=2*sinhalf*coshalf
        q0=b+e
        q1=q0+(a-b)*sinhalf**2+(c-e)*sinfull**2
        energy=m*(a-b)*sinhalf**2+n*(c-e)*sinfull**2
        upper=4*u
        response=upper**2*W
        assert q1>F(99,100)*response
        assert 0<energy<=max(m,n)*response
        p=F(1,2**((max(m,n)+1)*t))
        assert q0<p**2
        # The opposite orientation would report both source levels.
        assert a+c>1-p**2
        info=information(p,q0,q1)
        assert info>=decimal(p*q1)*decimal(1/p).ln()-2*decimal(p)
        assert info>D(t)*D(2).ln()*decimal(p*energy)
        fixednoise=information(p,F(1,4),F(1,2))
        if fixednoise<decimal(p/2)*decimal(1/p).ln()-2*decimal(p):
            failures+=1
        count+=1
    return count,failures


def saturation():
    # A visible and a hidden two-level factor each contribute their
    # own log pressure. The latter can lower the exponent.
    n=0
    for m,h,t in product((2,3),(1,),(8,16,32)):
        Pvis=(D(1)+D(2)**(-m*t)).ln()
        Phid=(D(1)+D(2)**(-h*t)).ln()
        gamma=-Pvis.ln()/t
        mixed=-(Pvis+Phid).ln()/t
        assert abs(gamma-D(m)*D(2).ln())<D("0.001")
        assert abs(mixed-D(h)*D(2).ln())<D("0.001")
        assert mixed<gamma
        n+=1
    return n


if __name__=="__main__":
    with localcontext() as ctx:
        ctx.prec=120
        print("Polynomial tests, negative-transfer controls", polynomial())
        print("Thermal systems, failures at fixed noise", thermal())
        print("Visible and hidden factor controls", saturation())
