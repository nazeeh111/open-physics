"""Rational benchmark inputs. The coefficients define the problem, without fitted roots."""
from fractions import Fraction as Q
from math import comb, factorial

from algebra import add, mul, power, scale


def cheb(j):
    a, b = [1], [0, 1]
    for _ in range(j):
        a, b = b, add([0]+scale(b, 2), scale(a, -1))
    return a


def even(d, fn):
    return [fn(j//2) if j % 2 == 0 else 0 for j in range(2*d+1)]


def shifted(weights):
    p = [0]
    for a in reversed(weights):
        p = add(mul([1, 0, -1], p), [a])
    return p


def harmonic(d, odd=False):
    return sum((Q(1, 2*i+1 if odd else i+1) for i in range(d)), Q(0))


def entropy(d, k):
    """Approximate -x log x by c*x - x^k*R(x)."""
    if k == 2:
        c = harmonic(d+1, True)
        r = shifted([Q(comb(2*j, j), 4**j)*(c-harmonic(j, True)) for j in range(d+1)])
        return c, r
    if k == 3:
        c = harmonic(d+1)/2
        return c, shifted([c-harmonic(j)/2 for j in range(d+1)])
    raise ValueError("entropy requires two or three threads")


def transform(kind, d, k, param=0):
    if kind == "moment":
        if k not in (2, 4, 6, 8) or 2*d+k != 24 or param != 1:
            raise ValueError("this sweep fixes x^8 times the order-eight Gaussian")
        return [0]*(8-k)+even(8, lambda j: Q((-1)**j, factorial(j)))
    if d % 2 or d < 2:
        raise ValueError("these benchmarks use even positive half-degrees")
    if kind == "cheb":
        return power(cheb(d), 2)
    if kind == "gauss":
        return even(d, lambda j: Q((-param)**j, factorial(j)))
    if kind == "cos":
        return power(even(d//2, lambda j: Q((-param**2)**j, factorial(2*j))), 2)
    if kind == "entropy":
        return entropy(d, k)[1]
    if kind == "lorentz":
        a = Q(param, param+1)
        return shifted([(1-a)*a**j for j in range(d+1)])
    if kind == "power":
        return [0]*(2*d)+[1]
    if kind == "notch":
        if (d, k, param) != (4, 2, 0):
            raise ValueError("the quadratic notch uses D=4 and two threads")
        return power([Q(-4, 5), 0, Q(9, 5)], 4)
    if kind == "amplify":
        if (d, k, param) != (6, 2, 0):
            raise ValueError("cubic amplification uses D=6 and two threads")
        return power([0, Q(3, 2), 0, -Q(1, 2)], 4)
    if kind == "pair":
        return power(scale(add(cheb(d//2), scale(cheb(d//2-2), -1)), Q(1, 2)), 4)
    if kind == "triple":
        return power(add(add(cheb(d//2), cheb(d//2-2)), scale(cheb(d//2-4), -1)), 4)
    if kind == "ripple":
        return power(cheb(d//2), 4)
    raise ValueError(kind)


def bias(kind, d, k, param=0, delta=Q(1, 3)):
    """Absolute trace bias for a density matrix, conditional on the entropy cutoff."""
    if kind == "moment":
        return Q(1, factorial(9))
    if kind == "gauss":
        return Q(param**(d+1), factorial(d+1))
    if kind == "cos":
        r = Q(param**(d+2), factorial(d+2))
        return r*(2+r)
    if kind == "lorentz":
        return Q(param, param+1)**(d+1)
    if kind == "entropy":
        u = 1-delta*delta
        if k == 2:
            return Q(comb(2*d+2, d+1), 4**(d+1))*u**(d+2)/((2*d+3)*delta**3)
        return u**(d+2)/(2*(d+2)*delta**2)
    return Q(0)
