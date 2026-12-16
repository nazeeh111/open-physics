"""Exact coefficient, limiting constant and separate-convexity controls."""
from fractions import Fraction as F


def p(periods,s):
    # Units log k. Each fixed triple gives a trace of powers with integer
    # multiplicity k^(s D) and eigenvalue k^(-D), D=prod(ell-s).
    out=F(-1)
    for a in periods:
        assert a>=s
        out*=1-F(s,a)
    return out


def check():
    count=0
    for s in (4,6,10):
        for m in range(2,51):
            L=m*s
            for q in range(2,m+1):
                t=q*s
                alpha=F(t*(L-s),L*(t-s))
                assert alpha-1==F(s*(L-t),L*(t-s))
                assert alpha==(1-F(1,m))/(1-F(1,q))
                assert sum(alpha**j*(alpha-1) for j in range(4))==alpha**4-1
                num=(alpha**4-1)/q**3
                den=alpha**4/q**4
                assert s**4+num*s*t**3-den*t**4==0
                pl,pt,pr=p([L]*4,s),p([t]*4,s),p([s,t,t,t],s)
                assert pr>=pt>=pl
                assert pl==alpha**4*pt-(alpha**4-1)*pr
                if m>q:
                    assert pl<alpha**3*pt-(alpha**3-1)*pr
                count+=1
    assert 1+F(15,8)*2**3==2**4
    assert F(2)**(-24*16)==F(2)**(-384)
    # For q=2 the excess ratio coefficient in the m-independent
    # p_L lower bound tends to 15 from below.
    for k in (1,2,4,8,16):
        m=2**(k+7)
        alpha=2*(1-F(1,m))
        assert 15-F(1,2**k)<alpha**4-1<15
    print(count,"exact period triples, integer multiplicity equality model and normalization controls passed")
    print("Power three fails for every strict interpolation, coefficient 15 is approached from below")


if __name__=="__main__":
    check()
