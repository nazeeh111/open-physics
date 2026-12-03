"""Certified one-spatial-plaquette SU(2) time-spacing calibration (Python stdlib).

Run: python3 plaquette.py > thermal-calibration.csv

Use the radial character reduction of ../tube.md and ../tube_check.py, with
electric temporal coupling b=1/a and spatial Wilson coupling u=h*a.
Multiplication by exp(-u*(1-cos(theta))) in the orthonormal character basis
has matrix exp(-u)*(I_|n-m|(u)-I_(n+m+2)(u)), n,m >= 0. The temporal factor
in representation n on the four boundary links is c_n^4, c_n=I_(n+1)(b)/I_1(b).
Moving half of this factor to either side of the multiplication gives exactly
the same nonzero eigenvalues (AB and BA). The physical lattice energy gap is
log(lambda0/lambda1)/a. The continuous-time Hamiltonian is the tridiagonal
matrix with diagonal 2*n*(n+2)+h and neighboring entries -h/2.

The local theorem's conservative product condition covers h=1/16384. h=1 is
a comparison outside it. Both cases have exactly one open spatial square.
There is no spatial-volume or four-dimensional continuum extrapolation.

Floating-point Jacobi eigenvectors are only candidates. Rational Bessel
bounds and full-operator residuals certify each spectral enclosure below.
The third eigenvalue barriers and tail estimates appear next to their uses.
"""
import csv
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as F
from functools import lru_cache
from math import copysign, factorial, hypot, isqrt, sqrt
import sys


SCALE = 10**38
LAST = 12              # trial vector support: 0,...,LAST
CHECK_LAST = 2 * LAST  # directly enclose all transfer rows through CHECK_LAST


def down(x):
    return F((x*SCALE).__floor__(), SCALE)


def up(x):
    return -down(-x)


@lru_cache(maxsize=None)
def bessel(n, x):
    """Positive Taylor series with geometric bound on its remaining tail."""
    term = (x/2)**n / factorial(n)
    total = term
    k = 0
    while True:
        ratio = x*x / (4*(k+1)*(n+k+1))
        if ratio < 1:
            tail = term*ratio/(1-ratio)
            if tail <= total/F(10**40):
                return down(total), up(total+tail)
        term *= ratio
        total += term
        k += 1


def exp_minus(x):
    """Alternating series at 0 <= x <= 1/4, with rational outward rounding."""
    assert 0 <= x <= F(1,4)
    term = total = F(1)
    k = 0
    while abs(term) > F(1,SCALE):
        k += 1
        term *= -x/k
        total += term
    other = total-term
    return down(min(total,other)), up(max(total,other))


def jacobi(matrix):
    """Columns of an approximate eigenbasis of a small real symmetric matrix."""
    a = [[float(x) for x in row] for row in matrix]
    size = len(a)
    v = [[float(i == j) for j in range(size)] for i in range(size)]
    for _ in range(100*size*size):
        off,p,q = max((abs(a[i][j]),i,j) for i in range(size) for j in range(i))
        if off < 1e-17:
            break
        z = (a[q][q]-a[p][p])/(2*a[p][q])
        t = copysign(1.0,z)/(abs(z)+hypot(z,1.0))
        c = 1/sqrt(1+t*t)
        s = t*c
        a[p][p] -= t*a[p][q]
        a[q][q] += t*a[p][q]
        a[p][q] = a[q][p] = 0.0
        for i in range(size):
            if i != p and i != q:
                ap, aq = a[i][p],a[i][q]
                a[i][p] = a[p][i] = c*ap-s*aq
                a[i][q] = a[q][i] = s*ap+c*aq
            vp,vq = v[i][p],v[i][q]
            v[i][p],v[i][q] = c*vp-s*vq, s*vp+c*vq
    else:
        raise ArithmeticError("trial diagonalization did not converge")
    return sorted((a[j][j],[F(str(row[j])) for row in v]) for j in range(size))


def enclose(matrix, which, tail_sq):
    """Bound |true eigenvalue - Rayleigh candidate| by the certified residual."""
    # matrix includes checked rows outside the support of the trial vector.
    mid = [[(lo+hi)/2 for lo,hi in row] for row in matrix[:LAST+1]]
    norm_vectors = jacobi(mid)
    intervals = []
    for index in which:
        _,v = norm_vectors[index]
        norm = sum(x*x for x in v)
        mu = down(sum(v[i]*sum(e*x for e,x in zip(row,v))
                      for i,row in enumerate(mid)) / norm)
        residual = F(0)
        for i,row in enumerate(matrix):
            low = high = -mu*v[i] if i<=LAST else F(0)
            for (lo,hi),x in zip(row,v):
                if x < 0:
                    lo,hi = hi,lo
                low += lo*x
                high += hi*x
            residual += max(abs(low),abs(high))**2
        bound_sq = residual/norm + tail_sq
        radius = F(isqrt((bound_sq*SCALE*SCALE).__ceil__())+1,SCALE)
        intervals.append((mu-radius,mu+radius))
    return intervals


def hamiltonian(h):
    rows = []
    for i in range(LAST+2):
        row = []
        for j in range(LAST+1):
            value = 2*i*(i+2)+h if i==j else (-h/2 if abs(i-j)==1 else F(0))
            row.append((value,value))
        rows.append(row)
    e0,e1 = enclose(rows,(0,1),F(0))
    # Magnetic potential is nonnegative. The min-max third energy is >= 16.
    assert e0[1] < e1[0] and e1[1] < 16
    return e1[0]-e0[1], e1[1]-e0[0]


def transfer(h,a):
    b,u = 1/a,h*a
    blo,bhi = bessel(1,b)
    coeff = []
    for n in range(CHECK_LAST+1):
        il,ih = bessel(n+1,b)
        coeff.append((down(il/bhi),min(F(1),up(ih/blo))))
    el,eh = exp_minus(u)
    rows = []
    for n in range(CHECK_LAST+1):
        row = []
        for m in range(LAST+1):
            xl,xh = bessel(abs(n-m),u)
            yl,yh = bessel(n+m+2,u)
            lo = el*max(0,xl-yh)*(coeff[n][0]*coeff[m][0])**2
            hi = eh*(xh-yl)*(coeff[n][1]*coeff[m][1])**2
            row.append((down(lo),up(hi)))
        rows.append(row)
    # For n>CHECK_LAST and m<=LAST, entries <= I_(n-m)(u).
    # I_k(u) <= (u/2)^k exp(u²/4)/k!, by its series, and exp(x)<=1/(1-x).
    # Successive factorial-majorant ratios are <= u/(2*(k+1)).
    k = CHECK_LAST+1-LAST
    first = (u/2)**k / (factorial(k)*(1-u*u/4))
    tail_sq = (LAST+1)*first**2 / (1-(u/(2*(k+1)))**2)
    l0,l1 = enclose(rows,(-1,-2),tail_sq)
    # T=D M D <= D² since 0<=M<=I. I_(v+1)(b)/I_v(b)<1: integrate by
    # parts in the positive exp(b*cos θ) sin^(2v) θ Bessel representation
    # to express this ratio as the mean of cos θ. Thus the third largest
    # eigenvalue is <= c_2^4. Disjoint residual intervals above that
    # barrier each contain an eigenvalue, identifying the top two.
    assert l0[0] > l1[1] and l1[0] > coeff[2][1]**4
    return l0[0]/l1[1], l0[1]/l1[0]


def decimal_ratio(x,lower):
    with localcontext() as ctx:
        ctx.prec = 60
        ctx.rounding = ROUND_FLOOR if lower else ROUND_CEILING
        return Decimal(x.numerator)/Decimal(x.denominator)


def gap(h,a):
    lo,hi = transfer(h,a)
    with localcontext() as ctx:
        ctx.prec = 60
        # Decimal.ln is correctly rounded to nearest; take one ulp outward.
        ctx.rounding = ROUND_FLOOR
        low = decimal_ratio(lo,True).ln().next_minus()*a.denominator
        ctx.rounding = ROUND_CEILING
        high = decimal_ratio(hi,False).ln().next_plus()*a.denominator
    assert a.numerator==1
    return low,high


def main():
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["b0","h","a_time","gap_lower","gap_upper",
                  "Hamiltonian_gap_lower","Hamiltonian_gap_upper","absolute_difference_upper"])
    for h in (F(1,16384),F(1)):
        hl,hh = hamiltonian(h)
        ref = decimal_ratio(hl,True),decimal_ratio(hh,False)
        for denominator in (4,8,16,32,64):
            a = F(1,denominator)
            g = gap(h,a)
            # Round each printed endpoint outwards on a decimal grid.
            grid = Decimal("0.000000000001")
            bounds = [x.quantize(grid,rounding=mode) for x,mode in
                      zip((*g,*ref), (ROUND_FLOOR,ROUND_CEILING)*2)]
            gl,gh,rl,rh = bounds
            err = max(abs(gh-rl),abs(rh-gl))
            out.writerow([1,str(h),str(a),*bounds,err])


if __name__ == "__main__":
    main()
