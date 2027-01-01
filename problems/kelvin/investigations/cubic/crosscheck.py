"""Rational cross-check for the local boxes. Run beside verify.py in Python 3.11+.

The main proof uses fixed-point bounds. Here the only rounding in each box
is the square root. This script uses a different subdivision, evaluates the
one-dimensional maximum by its candidates, and checks the old rounding bug
on two actual corner inputs. The other four inequalities in the paper
(transport, projection, calibration and spherical moment) are inputs.
"""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Use assertions")


def radical(x):
    """Upper dyadic enclosure with explicit sign and square checks."""
    assert x >= 0
    n = isqrt((x.numerator << 96) // x.denominator)
    assert n*n*x.denominator <= (x.numerator << 96) < (n+1)**2*x.denominator
    return Q(n+1, 1 << 48)


def maximum(t, a, d):
    points = [0]
    if t:
        points.append(1/t)
    if t*a <= 1:
        points.append(a)
    if d > 0 and 10*a*t <= d:
        points.append(10*a/d)
    assert t or d > 0
    return max((10-d)*v**2-10*max(0,v-a)**2 for v in points)


def regression():
    from verify import G, R
    assert R == 10**12
    for T, X, D in [(46875000000, 166393962453, 61583895282),
                    (62500000000, 214119320056, 83179911181)]:
        t, a, d = [Q(i, R) for i in (T, X, D)]
        value = maximum(t, a, d)
        # Mutant uses a lower product in the subtrahend 1-Xt
        # and so it overestimates that subtrahend before squaring.
        old = max(0, R-X*T//R)
        num = 10*R-D-10*(old*old//R)
        def up(i):
            return -((-i*R)//T)
        assert Q(up(up(num)), R) < value <= Q(G(T, X, D), R)
    print("Two subtractions checked, both reversed-rounding controls rejected", flush=True)


K = Q(625, 6)
u = Q(273, 1000)


def slack(s0,s1,t0,t1,q0,q1):
    b = s1*t1**2
    e = (1-s0)*t1**2
    L = u*radical(b)+radical(2+Q(10,27)*b)
    H = radical(b)*L
    d = Q('.108')+Q('.48')*(q0/2-5*b/3-3*e/2-Q('1.634')*H)
    if not t0 and d <= 0:
        return -1
    x = Q('.3')*(radical((1-s0)*q1) + Q(10,9)*s1*t1
                   + Q('.817')/3*radical(s1)*L)
    required = Q(103,2)-4*s1-maximum(t0, x, d)
    if required <= 0:
        return -1
    if required*t0**2 >= K:
        return required
    omega = (1+radical(1-required*t0**2/K))/2
    flux = 1+b/3+Q('.409')*H+10*radical(omega)
    angular = radical((1-s0)*(4*flux+Q(7,5)*e))
    direct = radical(Q(16,15)*(1-s0)*q1)
    return required-(min(angular,direct)+L*radical(Q(12,5)*s1))**2


def cover():
    # Exact bisection chooses a relative length on each axis.
    todo = [(tuple(map(Q, (0,1,0,2,0,80))),0)]
    count = 0
    deepest = 0
    least = Q(1000)
    volume = 0
    while todo:
        box, depth = todo.pop()
        s,S,t,T,q,Q1 = box
        gap = slack(*box)
        if gap > 0:
            count += 1
            volume += (S-s)*(T-t)*(Q1-q)
            deepest = max(depth, deepest)
            least = min(least, gap)
            continue
        assert depth < 90, box
        lengths = ((S-s)/(Q(1,8)+min(s,1-S)), (T-t)/(Q(1,11)+t),
                   (Q1-q)/(Q(1,6)+q))
        i = 2*lengths.index(max(lengths))
        mid = (box[i]+box[i+1])/2
        todo.append((box[:i]+(mid,)+box[i+1:], depth+1))
        todo.append((box[:i+1]+(mid,)+box[i+2:], depth+1))
    assert volume == 160
    print("Local rational boxes",count,"depth",deepest,"volume",volume,
          "margin times 10^10 down",least*10**10//1)


if __name__ == "__main__":
    regression()
    cover()
