"""Exact Clifford and scalar checks, then numerical independent transfer comparisons."""
from cmath import exp as cexp
from fractions import Fraction as R
from itertools import product
from math import asin, asinh, cos, cosh, exp, log, log1p, pi, sin, sinh, sqrt


def exact_clifford():
    # Gamma matrices act as signed permutations with phases in powers of i.
    # The first four pairs of bits realize strings of Z ending in X or Y.
    def gamma(j, x):
        a, kind = divmod(j, 2)
        phase = 2 * (x & ((1 << a)-1)).bit_count()
        if kind:
            phase += 1 + 2*((x >> a) & 1)
        return x ^ (1 << a), phase % 4
    count = 0
    for x, j, k in product(range(16), range(8), range(8)):
        y, p = gamma(j,x)
        z, q = gamma(k,x)
        a, a1 = gamma(k,y)
        b, b1 = gamma(j,z)
        assert a == b
        if j == k:
            assert a == x and (p+a1) % 4 == 0
        else:
            assert (p+a1-q-b1) % 4 == 2
        count += 1
    print('exact Clifford sign and anticommutator cases',count)


def exact_normalization():
    r, s = R(1,32), R(77,6)
    a, b = (0,2,2,2), (1,1,1,3)
    for k in range(3):
        assert sum(j**k for j in a)==sum(j**k for j in b)
    for labels in (a,b):
        E = 42*R(1,2)
        for j in labels:
            E += 8*(1-8*r)*(2+(1-R(j,3))*R(2,3))
        assert E/s==6
        assert (42+len(labels)*8*3)/s<=12
    assert 64*R(7,8)/90==R(28,45)
    assert 16*R(7,8)/90==R(7,45)
    print('exact energy bounds, species moments and both thermal coefficients')


def grid(L):
    # No recentering is necessary for periodic trigonometric functions.
    return [(2*j+1)*pi/L for j in range(L)]


def laplace(k):
    return sum(2-2*cos(x) for x in k)


def scalar_functions(b):
    t = b*6/77
    h = exp(-t)
    v = 2*(1-(1+t)*h)/(t*t)
    z = (1-h)/t
    return z, [h*h*(j/3 + (1-j/3)*v) for j in range(4)]


def numerical_transfer():
    errs=[]
    r=1/32
    for L,b,labels in product(((2,3,4,5),(2,2,2,3),(3,5,2,7)),
                              (0.25,4.,11.,23.),
                              ((0,2,2,2),(1,1,1,3))):
        z, A=scalar_functions(b)
        V=L[0]*L[1]*L[2]*L[3]
        raw = 42*V*log(z)
        for k in product(*(grid(x) for x in L)):
            l=laplace(k)
            raw += 8*sum(log(r*l+(1-r*l)*A[j]) for j in labels)
        for t,n in enumerate(L):
            H=L[:t]+L[t+1:]
            spectral = 42*V*log(z)
            for j in labels:
                d=r*(1-A[j])
                m2=A[j]/d
                for p in product(*(grid(x) for x in H)):
                    w=2*asinh(sqrt(laplace(p)+m2)/2)
                    spectral += 8*n*(log(d)+w)+16*log1p(exp(-n*w))
            errs.append(abs(raw-spectral)/V)
    assert max(errs)<1e-10, max(errs)
    print('determinant versus spectral pressure, all axes, %d cases, max error %.3g'%
          (len(errs),max(errs)))


def numerical_modes():
    errs=[]
    # Compare B, C, I coefficients of the symbol separately.
    for n,x in product((2,3,4,7,13),(.02,.3,2.,10.)):
        w=2*asinh(sqrt(x)/2)
        for l in range(n):
            B=C=I=0j
            for q in grid(n):
                f=cexp(1j*l*q)/(n*(x+2-2*cos(q)))
                B+=f
                C+=(1-cos(q))*f
                I+=(-1j*sin(q))*f
            a=exp(-l*w)
            b=exp(-(n-l)*w)
            prop=(a-b)/(2*sinh(w)*(1+exp(-n*w)))
            errs.extend((abs(B-prop),abs(C-((1-cosh(w))*prop+(0 if l else .5))),
                         abs(I-((a+b)/(2*(1+exp(-n*w))) if l else 0))))
    assert max(errs)<1e-10, max(errs)
    print('contact and separated-time coefficients, %d cases, max error %.3g'%
          (len(errs),max(errs)))


if __name__=='__main__':
    exact_clifford()
    exact_normalization()
    numerical_transfer()
    numerical_modes()
