"""An independent exact check with natural logarithms and a Hessian determinant.

No input files or third-party packages. Bounds use integer multiples of 1/U.
All calls to at() take squared radii. For x in [0,1), f(x) is evaluated
as [2 log(1+sqrt(x)) + log(1/(1-x))]/(2 sqrt(x)), with the limit at zero.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod
from typing import NamedTuple, Optional

BITS = 96
U = 1 << BITS
N = 32
LOW = Q(79067552130, 10**11)
HIGH = Q(79067552131, 10**11)
c0 = int(LOW * U)
c1 = -int((-HIGH * U) // 1)


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def ceil(a, b):
    return -((-a) // b)


def down(*args):
    return prod(args) >> (BITS * (len(args)-1))


def up(*args):
    return -((-prod(args)) >> (BITS * (len(args)-1)))


def log_unit(n, d):
    """Return bounds for log(n/d), 1 <= n/d <= 2.

    x=(n-d)/(n+d) belongs to [0,1/3]. At each step v approximates
    U*x**j from below, with error <9/8 since it starts below 1 and
    the next error is bounded by 1 plus one ninth of the old error.
    Each floored summand therefore loses <4 units. The series tail
    costs <1 unit by the test in main().
    """
    check(d <= n <= 2*d, "logarithm range")
    a, b = n-d, n+d
    v, total = U*a//b, 0
    aa, bb = a*a, b*b
    for j in range(1, 2*N, 2):
        total += 2*v//j
        v = v*aa//bb
    return total, total + 4*N + 1


LOG2 = log_unit(2, 1)


def log_inv(z):
    """Return bounds for log(U/z) using powers of two."""
    k = BITS - (z.bit_length()-1)
    if z << k > U:
        k -= 1
    lo, hi = log_unit(U, z << k)
    return lo + k*LOG2[0], hi + k*LOG2[1]


class Values(NamedTuple):
    f: Optional[int]
    d: int
    e: int
    a: int   # (1-z)d(z)+2z e(z) = 1-2(1-z)d(z)


@lru_cache(None)
def at(z):
    check(0 <= z <= U, "argument outside unit interval")
    if z == U:
        end = Values(None, U//2, U//2, U)
        return end, end
    if z == 0:
        return (Values(U, U//3, 2*U//5, U//3),
                Values(U, ceil(U,3), ceil(2*U,5), ceil(U,3)))
    h = U-z
    r = isqrt(z*U)
    l0, l1 = log_inv(h)
    t0, t1 = log_unit(U+r, U)
    # Replacing the true root by its lower bound in log(1+root)
    # costs at most one unit since this log has derivative <=1.
    f0 = U*(l0+2*t0)//(2*(r+1))
    f1 = ceil(U*(l1+2*(t1+1)), 2*r)
    d0, d1 = (U*U-h*f1)//(2*z), ceil(U*U-h*f0, 2*z)
    # 4 z^2 e = 5 z-3 + 3 (1-z)^2 f.
    shift = (5*z-3*U)*U**2
    e0 = (shift + 3*h*h*f0)//(4*z*z)
    e1 = ceil(shift + 3*h*h*f1, 4*z*z)
    a0, a1 = U-ceil(2*h*d1,U), U-2*h*d0//U
    check(U//3 <= d0 <= d1 <= U//2 and 2*U//5 <= e0 <= e1 <= U//2,
          "derivative enclosure too wide")
    check(0 < a0 <= a1 and U <= f0 <= f1, "scalar enclosure")
    return Values(f0,d0,e0,a0), Values(f1,d1,e1,a1)


def root():
    a, b = Q(484541816896,10**12), Q(484541816897,10**12)
    # Inward rounding preserves a bracket for the outer rationals.
    l, h = ceil(a.numerator*U,a.denominator), int(b*U)
    check(l < h and at(l)[1].d < 3*U//8 < at(h)[0].d, "root")
    check(Q(1,3) < a < b < 1 and
          LOW < 1/((1-a)*(1+3*a)) < 1/((1-b)*(1+3*b)) < HIGH,
          "constant")


def gap(z):
    lo, hi = at(z)
    return max(0, lo.f - c1 - ceil(4*z*hi.d**2, U*lo.a))

def test(q0, q1, y0, y1):
    """q=(1-s)/(1-b), y=sqrt(1-b). Endpoints are exact dyadics.

    With D=d(s), E=e(s), d=d(b), A=qD+2(1-q)E, W=a(s), B=a(b),
    and M=f(s)-c f(b), the lower 2x2 Hessian minor of M/2 is
    H/(1-s)^3 where H=D W-c q B A. The determinant of the full
    3x3 matrix (M, grad M; grad M, Hess M/2) times (1-s)^3 equals

    H M - 4s D^3 + 4c q [(1-q)B+2b d] D^2 - 4 c^2 q b d^2 A
      = H (r(s)-c) + c b J,    where
    J = 4q[2d D^2 - c d^2 A - q B D^3/W] - H (f(b)-1)/b.

    The second form uses s A - (1-q) W = q b D.
    """
    b0, b1 = U-down(y1,y1), U-down(y0,y0)
    s0, s1 = U-down(q1,y1,y1), U-down(q0,y0,y0)
    l, h = at(s0)[0], at(s1)[1]
    j, k = at(b0)[0], at(b1)[1]
    # d, e, a increase. A decreases in q because 2E>D.
    A0 = down(q1,l.d) + 2*down(U-q1,l.e)
    A1 = up(q0,h.d) + 2*up(U-q0,h.e)
    H0 = down(l.d,l.a) - up(c1,q1,k.a,A1)
    if H0 <= 0:
        return 0
    # f(s) >= f(b). The first bound works also on squares touching y=0.
    M0 = down(U-c1, j.f)
    if b1 < U:
        M0 = max(M0, l.f - up(c1,k.f))
    gain = down(U-q1,j.a) + 2*down(b0,j.d)
    lhs = down(H0,M0) + 4*down(c0,q0,gain,l.d,l.d)
    rhs = 4*up(s1,h.d,h.d,h.d) + 4*up(c1,c1,q1,b1,k.d,k.d,A1)
    if lhs > rhs:
        return 1
    if b1 == U:
        return 0
    H1 = up(h.d,h.a) - down(c0,q0,j.a,A0)
    T0 = (2*down(j.d,l.d,l.d) - up(c1,k.d,k.d,A1)
          - ceil(q1*k.a*h.d**3, l.a*U**3))
    # Choose the endpoint by the sign of T0. The quotient (f(b)-1)/b
    # increases by its positive Taylor coefficients and extends to 1/3.
    J0 = 4*down(q0 if T0 >= 0 else q1,T0) - ceil(H1*(k.f-U), b1)
    if J0 >= 0:
        return 2
    R0 = 0
    if l.d >= 3*U//8:
        R0 = gap(s0)
    elif h.d <= 3*U//8:
        R0 = gap(s1)
    if H0*R0*U + c1*b1*J0 >= 0:
        return 3
    return 0


def main():
    check(9*U < 4*(2*N+1)*3**(2*N+1), "logarithm series tail")
    root()
    print("Checked root and coefficient", flush=True)
    counts = Counter()
    work = [(0,0,U,0)]
    while work:
        q,y,w,depth = work.pop()
        result = test(q,q+w,y,y+w)
        if result:
            counts[depth,result] += 1
        else:
            check(depth < 22 and BITS >= 3*(depth+1), (q,y,w,depth))
            v = w//2
            work.extend((q+i,y+j,v,depth+1) for i in (0,v) for j in (0,v))
    area = sum(Q(n,4**d) for (d,_),n in counts.items())
    check(area == 1, "coverage")
    print("depth direct axis-positive axis-gap")
    for d in sorted(set(d for d,_ in counts)):
        print(d, *(counts[d,v] for v in (1,2,3)))
    print(sum(counts.values()), "squares, area", area)
    print(at.cache_info())


if __name__ == "__main__":
    main()
