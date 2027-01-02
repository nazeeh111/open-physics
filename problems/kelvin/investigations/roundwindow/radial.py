"""A compact, nonnegative radial averaging kernel with small periodization error.

Run with Python 3.10+, NumPy and assertions. The transforms use signed
64-bit integers after an exact range check.
"""
import os
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm

if not __debug__:
    raise SystemExit("Enable assertions")

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
            "OMP_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"

R = F(40999, 10000)
SMOOTH = F(1, 20000)
K = 43
GRID = 230
# The entries at indices 1, 45 and 90 are placeholders for exact moment repair.
SEED = (
    1557790395083184896, -707558785795080576, 156315670720263840, -3397678691773508, -3002188048720810,
    -165278361170876, 13063389424705, 3947475250053, 636840892188, 51285125979,
    158049509859, 7221174442, -132146940, -925850195, -250651002,
    195007511, 110615360, 268790986, 149807126, 464164300,
    109841960, 24802680, 134923144, 63475269, 86768910,
    98841623, 96509020, 40789400, 14377472, 69439136,
    57788617, -3363689, 13603101, -25983875, 44382827,
    -12909433, 47362587, 16750320, -37573229, 23117784,
    -7391181, 26387394, -27354472, -27959637, 8442361,
    -22911266, -9045002, -1576965, -12071467, -8031129,
    -4411746, 2665776, -5285961, -27210619, 20501340,
    12369030, 2905778, -384736, -6598941, 16414771,
    -12514218, -5771350, -3399427, -1563952, 5130649,
    1318551, 642700, 3398425, 22077177, 1993931,
    22673647, -4070732, 9593566, -3377405, 22173019,
    3206226, -1120882, 3477986, 8163327, 12179445,
    3215351, 3613830, 6465600, 20326251, 3392606,
    14998728, -3381067, 11261210, 2439668, 13240787,
)
M = len(SEED)


def weights():
    """Repair the zeroth, second and fourth moments by Lagrange interpolation."""
    b = [F(t, 10**18) for t in SEED]
    for u, v, w in [(1, 45, 90), (45, 90, 1), (90, 1, 45)]:
        rhs = v*v*w*w
        rhs -= sum(y*(h*h-v*v)*(h*h-w*w) for h, y in enumerate(b, 1) if h != u)
        b[u-1] = rhs / ((u*u-v*v)*(u*u-w*w))
    assert len(b) == 90 and sum(b) == 1
    assert all(sum(x*h**p for h, x in enumerate(b, 1)) == 0 for p in [2,4])
    return b


def positive(b):
    """Prove positivity of the sine polynomial by Bernstein subdivision."""
    common = lcm(*(v.denominator for v in b))
    p, last = [0]*M, [0]*M
    current = [1] + [0]*(M-1)
    for j, weight in enumerate(b, 1):
        w = int(weight*common)*j*(-1)**(j+1)
        for k, x in enumerate(current):
            p[k] += w*x
        last, current = current, [2*x-y for x, y in zip([0]+current[:-1], last)]
    # Substitute x=2t-1 and convert to degree M-1 Bernstein controls.
    # The controls have the common positive factor common*(M-1)!.
    power = [sum(p[l]*comb(l,i)*(-1)**(l-i) for l in range(i,M))*2**i
             for i in range(M)]
    z = [v*factorial(i)*factorial(M-1-i) for i,v in enumerate(power)]
    controls = [sum(comb(j,i)*z[i] for i in range(j+1)) for j in range(M)]

    def check(y, depth):
        if min(y) >= 0:
            return 1
        assert depth > 0
        left, right = [], []
        while y:
            left.append(y[0] << (len(y)-1))
            right.append(y[-1] << (len(y)-1))
            y = [x+w for x,w in zip(y,y[1:])]
        return check(left, depth-1) + check(right[::-1], depth-1)

    return check(controls, 10)


def tails(b):
    assert R*K > M
    moment = abs(sum(x*i**6 for i,x in enumerate(b,1)))
    residual = sum(abs(x)*i**8 for i,x in enumerate(b,1)) / ((R*K)**2-M*M)
    factor = (moment+residual)/(F(31415,10000)*R**7)
    c = F(K)
    return factor*(1/c**6+F(256,100)/c**5+F(3,5)*F(22,7)/c**4)


T = 10**36
PI = 3141592653589793238462643383279502884
H = 10**18
D = 10**6


def check_pi():
    def atan(n):
        lo = sum(F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(80))
        return lo, lo+F(1,161*n**161)
    a,c = atan(5)
    d,e = atan(239)
    assert PI < T*(16*a-4*e) <= T*(16*c-4*d) < PI+1
    assert F(31415,10000) < F(PI,T) < F(PI+1,T) < F(22,7)


def sine(x):
    """T times sin(pi*x/T), absolute error below eight integer units."""
    i = (x+T//2)//T
    t = (x-i*T)*PI//T
    y = T
    for j in range(50,0,-2):
        y = T-t*t*y//(T*T*j*(j+1))
    return (-1 if i%2 else 1)*(t*y//T)


def coefficients(b):
    """Rounded Fourier coefficients on the cube, indexed by squared norm."""
    rr = R**2
    den = rr.denominator
    data = [(w.numerator*T*j*j*den, w.denominator, j*j*den)
            for j,w in enumerate(b,1)]
    def coeff(k):
        if k == 0:
            return 0
        n = rr.numerator*k
        x = isqrt(n*T*T//den)
        assert x >= 4*T
        u = sine(x)*T*T//(PI*x)
        assert all(t != n for a,l,t in data)
        v = sum(a//(l*(t-n)) for a,l,t in data)
        assert abs(v) < 10**6*T
        return (u*v*H+T*T//2)//T**2
    shells = {x*x+y*y+z*z for x in range(K+1)
              for y in range(x+1) for z in range(y+1)}
    return [coeff(k) if k in shells else 0 for k in range(3*K*K+1)]


def grid(coeff):
    """Three integer cosine transforms on the nonnegative octant."""
    import numpy as np

    n = 2*K+1
    axis = range(K+1)
    matrix = [[[(1 if i==0 else 2)*(1 if j==0 else 2)*(1 if k==0 else 2)*
                coeff[i*i+j*j+k*k] for k in axis] for j in axis] for i in axis]
    q = sum(abs(t) for plane in matrix for row in plane for t in row)
    assert D*(q+3*n*n) < 2**63-1
    cosine = [(D*sine(T//2+j*T//GRID)+T//2)//T for j in range(2*GRID)]
    assert max(map(abs,cosine)) <= D
    c = np.array([[cosine[(i*j)%(2*GRID)] for i in range(GRID+1)]
                  for j in axis], dtype=np.int64)
    a = np.array(matrix, dtype=np.int64)
    # After each contraction move the next frequency to the last axis.
    b = np.moveaxis(a @ c // D, 1, 2)
    b = np.moveaxis(b @ c // D, 0, 2)
    # Permutation symmetry of the exact polynomial covers the other half.
    maximum=0
    for i in range(GRID+1):
        val = b[i,:i+1] @ c
        maximum = max(maximum, -int(val.min()), int(val.max()))
    grid_bound = F(maximum,H*D)
    error = F(n**3+n*n+n,H) + F(3*q,H*D)
    return grid_bound, error


def main():
    check_pi()
    b = weights()
    print("sine modes", M, "nonnegative Bernstein intervals", positive(b), flush=True)
    coeff = coefficients(b)
    bound, error = grid(coeff)
    ratio = F(22,7)**2*K*K/(8*GRID*GRID)
    assert 0 < ratio < 1
    factor = (1-ratio)**(-3)
    tail = tails(b)
    total = factor*(bound+error)+tail
    def up(x):
        return -((-x*10**15)//1)
    print("base radius", R, "smoothing radius", SMOOTH)
    print("frequency cutoff", K, "grid denominator", GRID)
    print("grid, rounding, interpolated, tail in units of 10^-15, rounded up")
    print(up(bound), up(error), up(factor*(bound+error)), up(tail))
    print("uniform error at most", up(total), "times 10^-15")
    assert R+SMOOTH < F(41,10)
    assert up(bound) <= 7756214 and up(error) <= 1693
    assert up(factor*(bound+error)) <= 8855662 and up(tail) <= 635121
    assert up(total) <= 9490782
    assert total < F(9491,10**12)


if __name__ == "__main__":
    main()
