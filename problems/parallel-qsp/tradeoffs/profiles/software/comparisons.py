#!/usr/bin/env python3
"""Verify outward constants and the reported finite comparison on every supplied input."""
from fractions import Fraction as Q
from math import factorial
from examples import B, logarithm, plus, interval, times, require, realize, examples


def constants():
    hi = Q(11, 4)
    require(sum(Q(1, factorial(k)) for k in range(7)) + Q(8, 7*factorial(7)) < hi)
    require(hi < 4 and hi**5 < 200 and hi**6 < 1000 and hi**7 < 1200)
    require(sum(Q(7, 10)**k / factorial(k) for k in range(6)) > 2)
    delta, h, eps = Q(1, 700), Q(7), Q(1, 100)
    z = 32*delta
    a = Q('1.013')
    require((1+Q('1.7')/h)/(1-delta) < Q('1.26'))
    require(Q('1.26')/(1-Q('1.26')*eps) < Q('1.28'))
    require(1 + Q('1.28')*eps < a)
    require(2/(4-z) < Q('.51'))
    require(Q('.64')+Q('.51')/(2*h) < Q('.68'))
    require(a*a/(8*(1-a*z)) < Q('.14'))
    require((1-2*delta)*(2-a)/2+(2-a)/(2*(3-a))-delta/4 > Q('.5'))
    for beta, count, cap in (('0.74', 1, '1.76'), ('0.83', 2, '2.06')):
        require(Q('.64')+count*(a+Q('.25'))/(2*h) < Q(beta))
        require(Q(beta)*Q(9, 4)+81*count/(128*h) < Q(cap))
    require(Q('.83')/100+8*delta < Q('.02') < Q('.05')/Q('2.25'))
    require(Q('.68')*2+Q('.14')*4/h <= Q('1.44'))
    require(8/(h*(1-4*delta)) < Q('1.16'))
    require(Q('1.76')+Q('1.44')+Q('.63')+Q('1.16') < 5)
    require(Q('2.06')+Q('1.44')+Q('.63') < 5)
    print('All multiplier and clipping comparisons passed.')


def thresholds():
    e0 = sum(Q(1, factorial(j)) for j in range(21))
    e1 = e0 + Q(22, 21*factorial(21))
    passed = 0
    hits = 0
    print('index degree condition observed delta*10^8 [lo,hi]')
    for i, (a, b) in enumerate(examples):
        T = len(a)+len(b)
        for n in (1 << 17, 1 << 25):
            _, count, l, u, _, _, x, y = realize(a, b, n)
            require(count == 2**(T-1))
            # Conservative intervals even after the previous decimal display.
            c = (l*B//10**10, -((-u*B)//10**10))
            p = plus(logarithm(n), c)
            threshold = times(T, logarithm(16))
            low = plus(threshold, interval((T+1)/e1))[0]
            high = plus(threshold, interval((T+1)/e0))[1]
            require(p[0] >= high or p[1] < low)
            applicable = p[0] >= high
            passed += applicable
            lower, upper = times(10*T*T, logarithm(2*n))
            observed = max(y-l, u-x)*B*n <= 10**10*lower
            require(observed or max(x-u, l-y)*B*n > 10**10*upper)
            require(observed or not applicable)
            hits += observed
            print(i, n, int(applicable), int(observed), (x-u)//100, -((l-y)//100))
    require((passed, hits) == (9, 14))
    print('Sufficient condition and two-sided comparisons', passed, hits)


if __name__ == '__main__':
    constants()
    thresholds()
