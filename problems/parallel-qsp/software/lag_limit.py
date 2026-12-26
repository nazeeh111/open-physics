#!/usr/bin/env python3
"""Rational checks for the isolated roots and the lower constant. No floating point."""
from fractions import Fraction as Q
from math import factorial
from verify import require
from replay import decimal


def exp_bounds(t):
    """Positive argument, geometric tail beginning at power 81."""
    require(0 <= t <= 5, "exponential range")
    a = sum(t**i / Q(factorial(i)) for i in range(81))
    return a, a + (t**81 / factorial(81)) / (1-t/82)


def check():
    # Input decimals name rational endpoints.
    l = Q("1.19967864025773383391")
    u = Q("1.19967864025773383392")
    a = Q("0.81002735209794775085")
    b = Q("0.81002735209794775088")
    require((l-1)*exp_bounds(2*l)[1] < l+1 and
            (u-1)*exp_bounds(2*u)[0] > u+1, "lambda bracket")
    jl, ju = a*a+1-u*u, b*b+1-l*l
    require((a*a+1-l*l)*exp_bounds(1+a+u)[1] < 2*(l+1) and
            (b*b+1-u*u)*exp_bounds(1+b+l)[0] > 2*(u+1), "alpha bracket")
    require(0 < jl <= ju < Q(24,100), "weighted quadratic")
    require((b-Q(1,5))**2 < l*l-1 and (1-a)**2 < l*l-1, "root locations")
    denom = (Q(1,4)+Q(8,21)*exp_bounds(Q(1,2))[1] +
             exp_bounds(Q(2))[1]/6+exp_bounds(Q(4))[1]/28)
    require(denom*Q(24,100) < 1, "cubic bound")
    require(exp_bounds(Q(6,5))[1] < 5 and
            exp_bounds(Q(11,5))[1] < 100 and exp_bounds(Q(11,5))[0] > 4,
            "singleton extremizers")
    e, E = exp_bounds(Q(1))
    low, high = Q("3.683430570564699"), Q("3.683430570564700")
    require(low**2*E*ju < 8 < high**2*e*jl, "square-root bracket")
    # Two-location asymptotic constant sqrt(2/omega), omega exp(1+omega)=1.
    t = Q("0.2784")
    require(t*exp_bounds(1+t)[1] < 1 and 2 < Q("2.681")**2*t, "two types")
    print("J between", decimal(jl, False), "and", decimal(ju))
    print("asymptotic coefficient between", decimal(low, False), "and", decimal(high))
    return low, high


if __name__ == "__main__":
    check()
