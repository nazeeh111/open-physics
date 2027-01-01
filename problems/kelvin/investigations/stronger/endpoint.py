"""Paired angular cost and cut-weight verification, with exact fractions."""
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proofs"))
from lower import pi_lower
from envelope import read, spread, radial

if not __debug__:
    raise RuntimeError("Enable assertions")
h, H, r = F(13, 20), F(33, 50), F(1, 3)
q, a, alpha, eta = 6, F(39, 100), F(13, 2000), F(267, 250)
J, price = F(2*q*q, 3), F(95, 2)
K, c, slope = F(2236, 1000), F(7, 5), F(19, 5)
cutoff, gain = F(22, 1000), F(73, 10000)
raw = F(537985172324736771, 4096000000000000000)


def upper_sqrt(x):
    assert x >= 0
    b = 10**13
    return F(isqrt(x.numerator*b*b//x.denominator)+1, b)


def up(x, scale=10**9):
    return -(-x.numerator*scale//x.denominator)


def positive(poly, left, right, n=100):
    """Prove nonnegativity on the full interval by the Bernstein basis."""
    degree = len(poly)-1
    width = (right-left)/n
    smallest = 10**6
    for j in range(n):
        u = left+j*width
        coeff = [width**i*sum(poly[k]*comb(k, i)*u**(k-i)
                              for k in range(i, degree+1)) for i in range(degree+1)]
        for i in range(degree+1):
            bern = sum(coeff[k]*F(comb(i, k), comb(degree, k)) for k in range(i+1))
            smallest = min(smallest, bern)
    assert smallest >= 0, smallest
    return smallest


def angular():
    # Prove 2/3(1-z^3)+1/10(1-z^5) <= 3.8 f(z).
    area = [F(218, 1000), 0, F(-133, 1000), 0, F(-35, 1000), 0, F(-5, 100)]
    rank = [slope*x for x in area]
    rank[0] -= F(23, 30)
    rank[3] += F(2, 3)
    rank[5] += F(1, 10)
    assert sum(rank) == 0
    positive(rank, F(0), F(1))
    assert 0 < a < h < H < 1 and 0 < r < h
    assert 1+alpha*J*(2*a-2*h)>0
    # Primitive integrals of u times the upper bound for the angular loss.
    g = h*(1+alpha*J*(2*a-h))
    k = 1+2*alpha*J*a
    left = [0, 0, g/2, 0, -k/(4*r)+2*alpha/r**2, 0, alpha*J/(6*r*r)]
    right = [0, 0, (g+2*alpha)/2, -k/3, alpha*J/4, 0, 0]

    def at(p, x):
        return sum(v*x**i for i, v in enumerate(p))
    target = [eta*H**3/6, 0, -eta*H/2, eta/3, 0, 0, 0]
    margins = []
    for coeff, lo, hi, total in [
        (left, F(0), r, at(right, h)-at(right, r)+at(left, r)),
        (right, r, h, at(right, h)),
    ]:
        diff = [w+x for w, x in zip(target, coeff)]
        diff[0] -= total
        margins.append(positive(diff, lo, hi))
    print("rank polynomial nonnegative, angular Bernstein lower x 10^12",
          *(int(x*10**12) for x in margins))


def constants():
    n, rows = read(ROOT / "proofs" / "shell.json")
    ca, cb, cc, ce = [spread(n, row) for row in rows]
    print("radial support upper x 10^12", *(up(x, 10**12) for x in (ca, cb, cc, ce)))
    assert h*3*(1+cutoff) <= 4*h*c
    # b = h(2+sqrt(6))/4. Use opposite rounding for a reciprocal.
    bup = h*(2+upper_sqrt(F(6)))/4
    inv_b = 2*(upper_sqrt(F(6))-2)/h
    b2 = 4+q*a+8/r+6*eta*(cb+cc+ce)
    b3 = eta*(6*ca+3*cc/2)
    wb = q*a/3+eta*(6*ca+3*cc+3*ce)
    return bup, inv_b, b2, b3, wb, (3*eta*cc, 6*eta*cb, 6*eta*ce)


def check_bin(lo, d, constants, Ulist):
    b, inv_b, b2, b3, wb, (p0, p1, p2) = constants
    root = upper_sqrt(F(1, 3))
    a0 = upper_sqrt(F(2, 27))
    phi = a0*d+upper_sqrt(2*d/3+19*d*d/27)
    rank = max(0, F(23, 30)-slope*(phi*root*inv_b+2*d))
    avg = 4*root*(upper_sqrt(K*K-rank)+20*d)+p0
    cap = 4*root*(K+20*d)+p0
    L = avg*avg/3+2*cap*(p1/4+p2/5)+p1**2/5+p1*p2/3+p2**2/7
    R = cap/(q+3)+p1/(q+4)+p2/(q+5)
    S = cap+p1+p2+upper_sqrt(8+J*max(a, h-a)**2)
    penalty = 4*b*(c+40*d)
    values = []
    for U in Ulist:
        assert U*alpha > F(1, 2*q+3)
        s = R/(U*alpha-F(1, 2*q+3))
        b1 = U/2+19*S*S/(54*U)+a0*S+wb
        if b1 <= b2:
            continue
        sq = b3*b3/(2*(b1-b2))
        cost = b1+penalty+sq-price
        values.append(((L+s*R)/U+sq+max(lo*cost, d*cost), U))
    return min(values)


def proof(replay=False):
    angular()
    con = constants()
    grid = 20000
    assert (grid*cutoff).denominator == 1
    # Any member of this finite list giving a valid upper bound suffices.
    Ulist = [F(u) for u in (58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70,
                             71, 72, 74, 76, 78, 81, 85, 90, 100, 115)]
    count = int(grid*cutoff)
    cost, index, arg = max((v, i, U)
                           for i in range(count)
                           for v, U in [check_bin(F(i, grid), F(i+1, grid), con, Ulist)])
    print("deficit bins", count, "largest upper x 10^9", up(cost),
          "bin", index, "U", arg, flush=True)
    if replay:
        value = radial(read(ROOT / "proofs" / "shell.json"), H, 3200, 2)
        assert value == raw
        print("replayed radial integral", value)
    else:
        print("using recorded radial integral", raw)
    D = (h-cost-eta*raw-alpha*J*(h-a)**2)/price
    charge = h/price
    assert price > h
    assert (price-h)*cutoff >= price*gain + h
    print("relative improvement lower x 10^10", int(D*10**10),
          "exterior charge", charge)
    assert D >= gain
    assert cost <= F(151997548, 10**9)
    assert h-F(151997548, 10**9)-eta*raw-alpha*J*(h-a)**2 > price*gain
    pi = pi_lower()
    scale = F(48359758, 10**7)
    assert scale**3 < 36*pi
    lower = scale*(1+gain)
    assert lower > F(487127, 100000)
    target = F(5288339, 10**6)
    bound = ((1-charge)*scale/(target-lower))**3
    assert 1495 < bound < 1496
    print("unit full area greater than", lower, "minimum volume x 1000 down",
          int(bound*1000))


if __name__ == "__main__":
    assert sys.argv[1:] in ([], ["--radial"])
    proof("--radial" in sys.argv)
