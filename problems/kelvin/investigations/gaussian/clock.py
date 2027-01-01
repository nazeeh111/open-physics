"""Certified lower quadrature for the Gaussian clock integral in dimension three.

Everything in the proof calculation uses Python integers and fractions.
Radii are measured in units of the radius of a ball of volume one.
"""
from fractions import Fraction as Q
from functools import cache
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Assertions are required")

S = Q(699, 2000)
R, T = 4, 10
NR, NT = 256, 192       # panels per unit of length
AR, AT = Q(1,40), Q(1,32)
BITS = 100
U = 1 << BITS
W = 1 << 430
NORM_TERMS = 422


def floor(x, scale=U):
    return x.numerator * scale // x.denominator


def ceiling(x, scale=U):
    return -floor(-x, scale)


def pi_interval():
    def atan(d):
        p = sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(38))
        return p, p + Q(1, 77*d**77)
    a,b = atan(5)
    c,d = atan(239)
    return 16*a-4*d, 16*b-4*c


PI_L, PI_H = pi_interval()
C0 = isqrt(floor(1/(2*PI_H), W*W))
C1 = 1+isqrt(floor(1/(2*PI_L), W*W))
assert 2*PI_H*C0*C0 <= W*W <= 2*PI_L*C1*C1


def updiv(a,b):
    assert b>0
    return -((-a)//b)


@cache
def normal(x):
    """Endpoints for Phi(x) and phi(x) at scale U, using Taylor at zero."""
    if x < 0:
        lo,hi,f,g = normal(-x)
        return U-hi, U-lo, f,g
    assert x <= 15
    y = x*x/2
    a,b = y.numerator,y.denominator
    lo = hi = W
    el = eh = al = ah = 0
    for k in range(NORM_TERMS):
        n = 2*k+1
        l,h = (lo,hi) if k%2==0 else (-hi,-lo)
        el += l
        eh += h
        al += l//n
        ah += updiv(h,n)
        lo = lo*a//(b*(k+1))
        hi = updiv(hi*a,b*(k+1))
    # First omitted term is positive, with decreasing magnitudes thereafter.
    assert NORM_TERMS % 2 == 0 and y < NORM_TERMS
    eh += hi
    ah += updiv(hi,2*NORM_TERMS+1)
    lc = U//2 + floor(x*Q(max(0,al)*C0, W*W))
    uc = U//2 + ceiling(x*Q(ah*C1, W*W))
    lp = max(0,el)*U*C0//(W*W)
    up = updiv(eh*U*C1,W*W)
    assert 0<=lp<=up and U//2<=lc<=min(U,uc)
    return lc,min(U,uc),lp,up


def mass(r):
    """Radial Gaussian mass of the unit-radius ball, normal variance S^2."""
    assert r>0
    a,b,c,d = normal((1-r)/S)
    e,f,g,h = normal((1+r)/S)
    scale = S/r
    low = a+e-U+(g-d)*scale.numerator//scale.denominator
    high = b+f-U+updiv((h-c)*scale.numerator,scale.denominator)
    assert max(0,low)<=min(high,U) and high>0
    return max(0,low),min(high,U)


def logpart(a,b):
    """Floor bound for 2 atanh(a/b) in units of 1/U."""
    assert 0<=3*a<=b
    z = a*U//b
    t = z
    total = 0
    for j in range(40):
        total += t//(2*j+1)
        t = (t*z*z) >> (2*BITS)
    return 2*total


LOG2 = logpart(1,3)


def nlog(n):
    """Lower bound for -log(n/U) when 0 < n <= U."""
    assert 0<n<=U
    k = BITS+1-n.bit_length()
    if n<<k > U:
        k -= 1
    r = n<<k
    assert U//2<=r<=U
    return k*LOG2+logpart(U-r,U+r)


def tdata(j):
    t = Q(2*j+1,2*NT)
    a,b,_,_ = normal(t)
    return nlog(b), nlog(U-a)


def series(n,x):
    return sum(x**k/factorial(k) for k in range(n+1))


def table(length, unit):
    step = ceiling(series(12,-Q(1,unit)))
    seq = [U]
    for _ in range(length):
        seq.append(updiv(step*seq[-1],U))
    return seq


COARSE = table(48*256,256)
FINE = table(4095,1<<20)


def power_up(a,p):
    """Upper bound on exp(-a/p), in units of 1/U."""
    if a>=48*p:
        return COARSE[-1]
    z = (a << BITS)//p
    k = z >> (BITS-20)
    rem = z-(k << (BITS-20))
    y = COARSE[k>>12]*FINE[k&4095]
    return updiv(y*(2*U*(U-rem)+rem*rem),2*U**3)


def lower_score(row, p, P):
    assert 0<=p<=P<=U and P>0
    total = 0
    for a,b in row:
        total += max(0,U-power_up(a,P)-power_up(b,P))
    return p*total


def integral():
    nodes = [tdata(j) for j in range(T*NT)]
    print("radial and score nodes",R*NR,T*NT,flush=True)
    num = 0
    for i in range(R*NR):
        r = Q(2*i+1,2*NR)
        pl,pu = mass(r)
        num += (2*i+1)**2 * lower_score(nodes,pl,pu)
    return Q(num,4*NR**3*NT*U**2)


def positive_exp_lower(x):
    assert x>0
    return series(120,x)


def tan_error(length, height, rate, sup, end):
    return 2*length*sup/(positive_exp_lower(2*PI_L*height*rate)-1)+height*end


def error():
    # Analytic rectangle bounds from the manuscript.
    assert AR*(R+1)/S**2 < PI_L/2
    amp = 1/(1-AR**2/(2*S**2))
    a = 3*T*(R**2+AR**2)*amp
    edge = a/positive_exp_lower((R-1)**2/(2*S**2))
    radial = tan_error(R,AR,NR,a,edge)
    # Phi has no zero and modulus below one on this strip.
    assert AT/(1-AT**2/2) < Q(1,2*(T+1))
    endpoint = 4/positive_exp_lower(Q(T*T,2))
    inner = tan_error(T,AT,NT,3,endpoint)
    bound = radial+inner*Q(R**3,3)
    assert bound < Q(1,10**11)
    print("midpoint error x 10^15 up", ceiling(bound,10**15),flush=True)
    return bound


def density(cut,S):
    # Raise to the sixth to remove both radicals.
    a = (36*PI_L)**2 * 8 * (cut/S)**6
    scale = 10**12
    lo,hi = 0,10*scale
    while hi-lo>1:
        m=(lo+hi)//2
        if Q(m,scale)**6<a: lo=m
        else: hi=m
    assert Q(lo,scale)**6<a<=Q(hi,scale)**6
    return lo


if __name__=='__main__':
    loss=error()
    lower=integral()-loss
    assert lower>0
    print("integral x 10^15 down", floor(lower,10**15),flush=True)
    value=density(lower,S)
    print("mean full perimeter x 10^12 down",value,flush=True)
    assert value>5091119450000

