"""Independent noncommuting two-dimensional and tensor-moment controls."""
from fractions import Fraction as F
from itertools import product
from math import log, sqrt


def dot(r,s):
    return sum(x*y for x,y in zip(r,s))


def entropy(r,s):
    # Bloch vectors r,s encode density matrices (I+r·σ)/2.
    a = sqrt(dot(r,r))
    b = sqrt(dot(s,s))
    assert a<=1 and 0<b<1
    probs = ((1+a)/2,(1-a)/2)
    projection = dot(r,s)/b
    return sum(x*log(x) for x in probs if x>0) - (
        (1+projection)*log((1+b)/2)+(1-projection)*log((1-b)/2))/2


def integral(r,s,n=8192):
    a,b,c = dot(r,r),dot(s,s),dot(r,s)
    # Midpoint integration in x=exp(-u). For t=1/x>=1 at most
    # one eigenvalue of rho - t sigma can be positive.
    val = 0
    wrong = 0
    for j in range(n):
        x = (j+0.5)/n
        f = max(0,(x-1+sqrt(max(0,x*x*a-2*x*c+b)))/(2*x))
        g = max(0,(x-1+sqrt(max(0,x*x*b-2*x*c+a)))/(2*x))
        val += f/x + g
        wrong += f + g/x
    return val/n,wrong/n


def moments():
    tests=0
    for n in range(1,7):
        for u,w in [(F(1,7),F(1,2)),(F(7,5),F(2,7)),(F(3),F(1,4))]:
            x1,x2,x3=(w*u**i for i in range(1,4))
            direct=sum((sum(y)*u)**3*w**sum(y)*(1-w)**(n-sum(y))
                       for y in product((0,1),repeat=n))
            assert direct/n == x3+3*(n-1)*x2*x1+(n-1)*(n-2)*x1**3
            assert 2*x2<=x1+x3
            tests+=1
    return tests


if __name__=="__main__":
    distinct = 0
    for r in ((1,0,0),(.1,.3,.1),(.4,.2,.4),(0,0,0)):
        for s in ((0,0,.5),(-.4,.3,.1),(.3,0,.4)):
            val,wrong = integral(r,s)
            assert abs(val-entropy(r,s)) < 1e-6
            distinct += abs(val-wrong)>1e-4
    assert distinct>=8
    print("12 Bloch integrals passed;",distinct,"detected the reversed weights")
    print(moments(),"exact independent tensor-moment tests passed")
