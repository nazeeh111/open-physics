"""Exact tests for finite transfers. Uses only the standard library.
The count search bins rational fractional parts. All product comparisons are rational. The separate Lean acceptance
theorems prove the inequalities on the entire indicated closed intervals.
"""
from fractions import Fraction as F
from math import ceil
from itertools import product


def require(b,label):
    if not b:
        raise ValueError(label)


def floor(x):
    return x.numerator//x.denominator


def select(c,L,tau,m1,a,b):
    # R=1. Divide all distances by R for other scales.
    require(0<tau<=c and c/2<=min(a,b) and max(a,b)<=L,"range")
    p=b/(a+b)
    m=m1+ceil(8*L/c)
    Q=ceil(100*L/tau)
    slots={}
    for i in range(Q+1):
        t=i*m*p
        digit=floor((t-floor(t))*Q)
        if digit in slots:
            u=slots[digit]
            j=floor(t)-floor(u*m*p)
            k=(i-u)*m-j
            require(j>0 and k>0 and m1<=j+k<=Q*m,"counts")
            require(abs(k*b-j*a)<=tau/20,"residual")
            return j,k
        slots[digit]=i
    raise ArithmeticError("no repeated bin")


def ratio(a,b,j,k,d):
    return ((d-a)/d)**(2*j)*((d+b)/d)**(2*k)


def main():
    # General rational counts test, including very small tolerances.
    pairs=steps=0
    for tau in (F(1,2),F(1,100),F(1,10**6)):
        for a,b in product((F(i,12) for i in range(3,49)), repeat=2):
            j,k=select(F(1,2),F(4),tau,73,a,b)
            pairs+=1
            steps=max(steps,j+k)
    print("Exact count choices",pairs,"largest total",steps)
    # Increase on the opposite far ray when centering is approximate.
    far=ratio(F(1),F(101,100),1,1,F(200))
    require(far>1,"positive tail")
    require(ratio(F(1),F(2),2,1,F(3))==F(400,729),"exact ratio")
    print("Far example exceeds one by",far-1)
    # Near guarantee: exp(-3)>1/27 from e<3.
    # Check an even stronger rational bound 1/27 at each test.
    tests=0
    for a,b,j,k in [(F(1),F(2),268,134),(F(2),F(1),134,268)]:
        for i in range(101):
            D=a+(3-a)*F(i,100)
            require(ratio(a,b,j,k,D)<F(1,27),"near gain")
            tests+=1
    print("Near products below 1/27",tests)
    # The following two numbers are computed independently of Lean's
    # evaluation. The actual universal interval claims are proved in Lean.
    size=ceil(4*(3+1)*(3+2)**2/F(1))
    bound=ceil(F(200))*(size+ceil(F(16)))
    require((size,bound)==(400,83200),"budget")
    print("Minimum and allowed total",size,bound)


if __name__=="__main__":
    main()
