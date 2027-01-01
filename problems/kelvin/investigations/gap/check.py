"""Exact checks for the periodic window, volume model and rate manuscripts."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb, isqrt
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "sampling"))
from spherical import P, directions, weights

n = 2
L = n*n
side = n**3
S = L*side
W = L**3
H = S**3
B = n+6
m = side**3
assert (S, W, H, B, m) == (32, 64, 32768, 8, 512)


def labels(width):
    # 4 unit lengths in x, split at the indicated voxel spacing. Last run can
    # be shorter. In y and z keep the unit intervals as individual factors.
    return (tuple(k//width for k in range(S)),) + (tuple(k//side for k in range(S)),)*2


def histogram(axes):
    groups = Counter(product(*axes))
    assert sum(groups.values()) == H
    return Counter(F(number, m) for number in groups.values())


a = labels(6)
b = labels(2)
big, small = F(3,4), F(1,4)
assert histogram(a) == {big:80, small:16}
assert histogram(b) == {small:256}
assert (histogram(a)[big]*4 == histogram(a)[small]*4+histogram(b)[small] == W*5)


@cache
def agreement(axis, shift):
    return sum(k == axis[(i+shift)%S] for i,k in enumerate(axis))


def cost(table, R, axes):
    # Agreement factorizes because these are product partitions. The interval
    # operations below use integer numerators and the common denominator P.
    lower = upper = total_lower = total_upper = 0
    for key, w in table.items():
        for x,y,z in directions(key):
            total_lower += w.l
            total_upper += w.u
            different = H - agreement(axes[0],x)*agreement(axes[1],y)*agreement(axes[2],z)
            lower += w.l*different
            upper += w.u*different
    assert total_lower <= P <= total_upper
    factor = F(6*side, R*P*H)
    return lower*factor, upper*factor


def bounds(name, lo, hi):
    scale = 10**13
    out_lo = lo*scale//1
    out_hi = -((-hi*scale)//1)
    assert out_lo <= out_hi <= out_lo+2
    def fmt(k):
        return f"{k//scale}.{k%scale:013d}"
    print(name, f"[{fmt(out_lo)}, {fmt(out_hi)}]")


def solve(R):
    data = weights(R)
    Alo, Ahi = cost(data, R, a)
    Blo, Bhi = cost(data, R, b)
    assert Ahi < Blo and Bhi-Alo < F(5*B,4)
    lo = (4*Alo+Blo)/5
    hi = (4*Ahi+Bhi)/5
    assert hi < min(Alo+B//4, Blo)
    print("kernel R", R, "orbits", len(data))
    bounds("A pair cost", Alo, Ahi)
    bounds("B pair cost", Blo, Bhi)
    bounds("pooled optimum", lo, hi)
    bounds("best pure cost including penalty", min(Alo+B//4,Blo), min(Ahi+B//4,Bhi))
    return lo,hi


def check_patterns():
    # Complete pattern family on these two block sizes, allowing 2m-1 pieces.
    count = 0
    for k in range(1,2*m):
        for i in range(k+1):
            j = k-i
            assert abs(3*i+j-4) >= i-j
            count += 1
    assert count == (2*m-1)*(m+1)
    print("pattern inequalities", count, "voxels per window", H)


def check_dual():
    # Non-affine member of the test class. Piecewise affine interpolation
    # extends the checks on this grid to the whole triangular domain.
    nodes = [0,0,0,1,2,3,4,4,4]  # denominator four
    k = len(nodes)-1
    for i,x in enumerate(nodes):
        assert 0 <= x <= 4 and x+nodes[k-i] == 4
        if i:
            assert 0 <= x-nodes[i-1] <= 1
        for j in range(k+1-i):
            assert x+nodes[j] <= nodes[i+j]
    print("dual shape verified for plateau profile with breakpoints 1/4, 3/4")


def positive_bernstein(function, a, b, degree, depth=0):
    # Exact interpolation in the Bernstein basis on a rational interval.
    assert depth < 12 and a < b
    matrix = []
    for j in range(degree+1):
        t = F(j, degree)
        values = [comb(degree,k)*t**k*(1-t)**(degree-k) for k in range(degree+1)]
        matrix.append(values + [function(a+t*(b-a))])
    for j in range(degree+1):
        pivot = matrix[j][j]
        assert pivot
        matrix[j] = [x/pivot for x in matrix[j]]
        for k in range(degree+1):
            if k != j:
                z = matrix[k][j]
                matrix[k] = [x-z*y for x,y in zip(matrix[k], matrix[j])]
    if min(row[-1] for row in matrix) > 0:
        return 1
    mid = (a+b)/2
    return (positive_bernstein(function, a, mid, degree, depth+1)
            + positive_bernstein(function, mid, b, degree, depth+1))


def check_model():
    k = F(111,112)
    p = F(3,4)
    low,high = F(1,6),F(97,100)
    def basis(t):
        return k + F(3,8)*(t-p)**2
    def cost_pair(t):
        return (1+t)*basis(t)
    def price(t):
        return t + (t-min(1,max(0,2*t-F(1,2))))/8
    def dy(t):
        return basis(t)+p*(1+t)*(t-p)
    def dx(t):
        return F(2,3)*cost_pair(t)-t*dy(t)
    assert basis(0)**3 < F(16,9)
    assert (cost_pair(low)-1)**3 > low**2
    assert cost_pair(high) > (4+2*high)/3 and dy(high) > F(2,3)
    assert (1+low)*k**3 > 1
    assert cost_pair(p)==F(111,64) and F(7,4)-cost_pair(p)==F(1,64)
    assert dy(p)==k and dx(p)==k*F(5,12)
    tests = [(dx,low,high,3),(dy,low,high,2),
             (lambda t:cost_pair(t)-F(37,40)*(F(91,75)+F(5,6)*t),F(0),F(1),3)]
    points = [F(0),F(1,4),p,F(1)]
    tests.extend((lambda t: cost_pair(t)-1-price(t),a,b,3)
                 for a,b in zip(points,points[1:]))
    total = sum(positive_bernstein(*test) for test in tests)
    assert F(23,25) - F(2,25)*4 > F(1,2)
    print("model signs", len(tests), "polynomials", total, "Bernstein intervals")
    print("model capped", k, "equal", 1, "chord shortfall", F(1,64))


def check_rate():
    # Analytic tiling by unit cubical blocks at n = 2**45. Only the local
    # geometric data enter here. No large graph is represented or optimized.
    n0 = 2**45
    A = 128
    h0 = F(1,n0**3)
    s0 = F(1,n0**2)
    r = F(1,A)
    assert 5**3 <= A and 3*r < F(1,2) and s0 <= r
    assert (1+4*s0)**3-(1-4*s0)**3 <= A*s0
    H0,E0 = A*h0, 2*A*A*s0
    S1 = 2048*A*(r**-3+1+90)
    S2 = 32768*A*r**-6
    assert 512*A*r**-3 + 1728*A*91 <= S1
    assert 4096*A*r**-6 + 13824*A*F(8,7) <= S2
    z = E0*S1
    rho_upper = H0*S1 + E0*(isqrt(A**3*S2.numerator)+1 + 8*A*A*r**-3)
    d = A*H0 + A*A*E0/(n0**3)+4*z*z
    assert S2.denominator == 1 and z < F(1,4)
    assert rho_upper < F(1,10**8) and d < F(1,10**18)
    print("rate constants verified for the marked unit grid at n = 2**45")


if __name__ == "__main__":
    check_patterns()
    check_dual()
    check_model()
    check_rate()
    short = solve(2*n)
    long = solve(6*n)
    assert short[0] > long[1]
    print("restricted LP, two window types, A frequency 4/5")
