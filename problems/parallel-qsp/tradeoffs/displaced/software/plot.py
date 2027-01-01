"""Generate or check the two curves and the finite Cauchy bounds."""
from fractions import Fraction as F
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
ROOT = HERE if (HERE/'displaced.tex').is_file() else HERE.parent


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def unit_log(x):
    """Bracket log x for a rational x between one and two."""
    z = (x-1)/(x+1)
    check(0 <= z <= F(1,3), "atanh input")
    term = z
    value = 0
    for j in range(15):
        value += 2*term/(2*j+1)
        term *= z*z
    return value, value+2*term/(31*(1-z*z))


LOG2 = unit_log(F(2))


def log_box(x):
    q = 0
    while x >= 2:
        x /= 2
        q += 1
    a,b = unit_log(x)
    return a+q*LOG2[0], b+q*LOG2[1]


def example(p):
    N = 2**p
    lo,hi = LOG2
    m = isqrt(N)//(p*hi)**2
    check(m == isqrt(N)//(p*lo)**2 and m >= 1, "m")
    b = F(1,isqrt(N))
    check(1-((1+b*b/2-b)*(1+b/2))**2 >= b/2, "Cauchy")
    exponent = 1+p//2+(2+p//2)*m-isqrt(N)//3
    check(exponent < 0 and 4*m/b < N/2, "tail and phase")
    print("N",N,"m",m,"relative tail below 2^",exponent,flush=True)
    return m


def coordinate(a,b=None):
    b = a if b is None else b
    j = (a*100000 + F(1,2))//1
    check(j >= 0 and j == (b*100000 + F(1,2))//1, "coordinate enclosure")
    return f"{j//100000}.{j%100000:05d}"


def shape(m):
    left,right = [],[]
    for i in range(121):
        u = F(i,20)
        x = coordinate(u*F(9,10))
        low = high = curvature = 0
        for j in range(1,m+1):
            a = 1+F(j,m+1)
            v,w = log_box(1+(u/a)**2)
            low += v/(2*m)
            high += w/(2*m)
            curvature += (u*u-a*a)/(u*u+a*a)**2/m
        if 3 <= u <= 5:
            check(curvature >= F(5,29**2), "negative curvature")
        left.append(f"({x},{coordinate(low*F(9,4),high*F(9,4))})")
        right.append(f"({x},{coordinate(6*(curvature+F(1,2)))})")
    def curve(name, pts):
        return (r"\newcommand{" + chr(92)+name+"}{%\n" +
                "\n".join("  "+" ".join(pts[i:i+4]) for i in range(0,len(pts),4)) +
                "%\n}\n")
    return curve("logPlot",left)+curve("curvaturePlot",right)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    values = {p:example(p) for p in (16,20,24,28,32,36,40)}
    data = shape(values[24])
    target = ROOT/"data.tex"
    if args.write:
        target.write_text(data,encoding="utf-8")
    check(target.read_text(encoding="utf-8")==data,"data.tex differs")
    print("Verified the two 121-point curves.")
