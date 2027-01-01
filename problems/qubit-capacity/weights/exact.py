"""Check the conditional bound on beta using rational enclosures only.
Run python3 -I -B exact.py. The calculation checks the three rows of
the qubit theorem. It does not optimize over channel powers.
"""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions to verify the inequalities.")

t = F(10127, 15000)
a, b = (1+t)/2, (1-t)/2
assert F(3,4)*(1-t) == F(4873,20000)
assert a/b == F(25127,4873)

# Positive powers x^(i/j) enclosed by a binary search with rational endpoints.
def power(x,y):
    if x <= 0 or y < 0:
        raise ValueError
    if y == 0:
        return F(1), F(1)
    den = 1 << 48
    i,j = y.numerator, y.denominator
    xi_num, xi_den = x.numerator**i, x.denominator**i
    lo,hi = 0, den
    rhs = xi_num*den**j
    while hi**j*xi_den <= rhs:
        hi *= 2
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**j*xi_den <= rhs:
            lo=mid
        else:
            hi=mid
    assert lo**j*xi_den <= rhs < hi**j*xi_den
    return F(lo,den), F(hi,den)

def root(x):
    den=1<<64
    lo=isqrt(x.numerator*den**2//x.denominator)
    return F(lo,den),F(lo+1,den)

p=F(9,50)
A,B=p*a+(1-p)*b,p*b+(1-p)*a
assert B>A
c2=(t/a)**2
disc=1-4*p*(1-p)*(1-c2)
dL,dH=root(disc)
lL,lH=(1-dH)/2,(1-dL)/2
mL=(p+(1-p)*c2-lH)/dH
mH=(p+(1-p)*c2-lL)/dL
assert 0<mL<mH<1
# (lower probability, lower eigenvalue, target receiver eigenvalue)
terms = [(a*mL,a*(1-lH),A),(a*(1-mH),a*lL,A),(b,b*p,B)]

upper_terms=[(a*mH,a*(1-lL),A),(a*(1-mL),a*lH,A),(b,b*p,B)]

def check_range(r, weight):
    lower=sum(prob*power(y/v,r)[0]*power(y/B,weight)[0] for prob,y,v in terms)
    upper=sum(prob*power(y/v,r)[1]*power(y/B,weight+F(1,1000))[1]
              for prob,y,v in upper_terms)
    # Negative forward secant slope of this convex function certifies the
    # lower endpoint of the function's range on [0, weight].
    assert upper<lower
    return lower

def main():
    for r,weight,minimum,target in [
        (F(11,50),F(3,1000),532058,F(223,1223)),
        (F(23,100),F(9,1000),72791,F(239,1239)),
        (F(231,1000),F(95,10000),107001,F(481,2481))
    ]:
        margin=check_range(r,weight)-1
        assert margin>F(minimum,10**9), (r,weight,float(margin))
        penalized=r+weight
        lower_xi=penalized/(1+penalized)
        assert lower_xi == target
        print(f"At r={r} no lambda in [0,{weight}] works. Gap > {minimum} x 10^-9.")
        print(f"If sigma >= {r}, beta > {penalized}, xi > {lower_xi}.")
    # Negative control. A larger weight escapes this particular test.
    assert sum(prob*power(y/v,F(23,100))[1]*power(y/B,F(1,50))[1]
               for prob,y,v in upper_terms) < 1
    # The two ratios in the circle example differ after squaring.
    assert F(1,25) != F(1,18)
    print("All rational comparisons and the negative control passed.")
if __name__=="__main__":
    main()
