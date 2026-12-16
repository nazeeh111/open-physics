"""Exact real and rational tests of seam averaging and the two exponent scales."""
from fractions import Fraction as F
from itertools import product

def quotient():
    count=0
    for den,a,p,b in product([8,16,32],range(1,8),range(1,8),range(1,8)):
        P=F(p,8)
        B=F(b,16)
        if B>P: continue
        z=F(a,den)
        upper=(1-z)*P+z*B
        assert upper<=1-z/2
        count+=1
    # P=z/4 is possible. Thus one cannot claim P-B>=1/2.
    weak=sum(F(p,8)-F(b,16)<F(1,2) for p in range(1,9) for b in range(1,min(9,2*p+1)))
    assert weak>0
    return count,weak
def amplitudes():
    good=stale=0
    for q,n in product(range(2,13),range(1,20)):
        # A unit plateau f and g=phase of a smaller-radius observation.
        u=F(n,64)
        x=(1-u*u)/(1+u*u)
        y=2*u/(1+u*u)
        a,b=F(1),F(0)
        for j in range(q-1):
            a,b=x*a-y*b,y*a+x*b
            assert a*a+b*b==1
            assert (1-a)**2+b*b<=(j+1)**2*((1-x)**2+y*y)
            stale+=int((1-a)**2+b*b>(1-x)**2+y*y)
            good+=1
    return good,stale
def rates():
    count=0
    for R,b in product(range(1,100),range(1,18)):
        beta=R**8*b**4
        s=R**2*b**2
        n=R**5*b**2
        assert s**2*R**4==beta
        assert n==s*R**3 and n*(R*s*s+R*R*s)<=2*beta*s
        assert s**4>=beta
        assert n**2==beta*R**2
        count+=1
    return count
if __name__=='__main__':
    print('center-averaging tests and rejected fixed good mass shortcuts',quotient())
    print('trace powers and single-power constant violations',amplitudes())
    print('pressure and conjugation exponents',rates())
