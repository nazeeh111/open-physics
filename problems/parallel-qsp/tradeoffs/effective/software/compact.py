"""Check the example with one raised point by integer and rational arithmetic."""
from fractions import Fraction as F
from math import isqrt
from argparse import ArgumentParser
from pathlib import Path


def require(test, data):
    if not test:
        raise AssertionError(data)


def row(R, k, A, plot=False):
    q = isqrt(R**3)
    n, r = k*q, k//2
    N = n-r
    d = F(r*(R+1), n)
    require(0 < d < 2 and R+1 < 2*q and 0 < A <= 1, (R,k,A))
    # w^N is rational even if m_0 is not.
    power = (d/A)**r * F(N,n)**N
    require(0 < power < 1, "The chosen distance must exceed m_0")
    den = 1 << 64
    lo, hi = 0, den
    rhs = power.numerator << (64*N)
    while hi-lo > 1:
        i = (lo+hi)//2
        if i**N * power.denominator <= rhs:
            lo = i
        else:
            hi = i
    lower, upper = F(lo,den), F(hi,den)
    def horizontal(w):
        return (A**2+(R+1)**2*(1-w*w))/(2*(R+1))
    u0, u1 = horizontal(upper), horizontal(lower)
    require(0 < u0 <= u1 < A, (R,k,A,u0,u1))
    # The maximum of the marked factor on I is less than at the extra point.
    real = F(R+1,q)*F(q-1,q)**(q-1)
    require(A*lower**(q-1) > real, "A marked factor peaks on the real line")
    # The two squared distances in the article satisfy this identity identically.
    for w in (lower,upper):
        u = horizontal(w)
        require((R+1-u)**2 + A*A-u*u == (R+1)**2*w*w, "distance identity")
    def floor_root(t):
        return isqrt((10**16 * t.numerator)//t.denominator)
    h = floor_root(A*A-u1*u1)
    require(h == floor_root(A*A-u0*u0), "height enclosure")
    exponent = q*(k-r)
    f0 = (10**8 * den**exponent)//hi**exponent
    f1 = (10**8 * den**exponent)//lo**exponent
    require(f0 == f1, "ratio enclosure")
    def decimal(x):
        return f"{x//10**8}.{x%10**8:08d}"
    data = (n, decimal(h), decimal(f0))
    if not plot:
        return data
    # Exact rational intervals for the illustration (first row, r=1).
    require(r == 1, "This illustration has one marked factor")
    def coord(a, b):
        x = (10**5*a + F(1,2))//1
        y = (10**5*b + F(1,2))//1
        require(x == y, "coordinate enclosure")
        return f"{x//10**5}.{x%10**5:05d}"
    X = coord(5*(1-u1), 5*(1-u0))
    Y = coord(5*F(h,10**8), 5*F(h+1,10**8))
    src = [r"\newcommand{\raisedX}{" + X + "}",
           r"\newcommand{\raisedY}{" + Y + "}"]
    for name, a, p in (("markedPlot",1,q-1), ("farPlot",0,q), ("wholePlot",1,N)):
        pts = []
        for i in range(65):
            x = F(i,64)
            factor = ((1-x)/A)**a * ((R+x)/(R+1))**p
            hor = coord(5*x, 5*x)
            ver = coord(factor/upper**p, factor/lower**p)
            pts.append(f"({hor},{ver})")
        src.append(r"\newcommand{" + chr(92) + name + "}{%")
        src.extend("  "+" ".join(pts[i:i+4]) for i in range(0,65,4))
        src.append("}")
    return data, "\n".join(src)+"\n"


if __name__ == "__main__":
    here = Path(__file__).resolve().parent.parent
    root = here if (here / "effective.tex").exists() else here.parent
    target = root / "raised.tex"
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    inputs = ((16,2,F(1,2)), (36,3,F(1,2)), (64,5,F(1,3)), (100,2,F(1,4)))
    print("R k A n height ratio")
    result, plot = row(*inputs[0], plot=True)
    print(*inputs[0], *result, flush=True)
    for R, k, A in inputs[1:]:
        print(R, k, A, *row(R,k,A), flush=True)
    if args.write:
        target.write_text(plot, encoding="utf-8")
    require(plot == target.read_text(encoding="utf-8"), "raised.tex differs")
    print("Checked location and three plotted series.")
