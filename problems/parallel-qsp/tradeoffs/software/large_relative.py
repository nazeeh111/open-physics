"""Compressed proof for the first successful degree cap at k=3.

Use the symbolic two-site factors in the paper. No loop or allocation
scales with the high multiplicity. All calculations here are rational.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, factorial, isqrt, prod
from pathlib import Path
from check import cheb, insist, load, rational

FILE = Path(__file__).resolve().parents[1]/"relative"/"large.json"
N = 600_000_000_000


def generate():
    # Locate all zeros of T_18, then cosh(acosh(20)/36).
    def isolate(n, a, b, y=0):
        for _ in range(38):
            m = (a+b)/2
            if (cheb(n, a)-y)*(cheb(n, m)-y) < 0:
                b = m
            else:
                a = m
        return [a, b]

    mesh = [Q(i, 256) for i in range(256, -257, -1)]
    roots = [isolate(18, a, b) for a,b in zip(mesh[1:], mesh)
             if cheb(18, a)*cheb(18, b) < 0]
    return dict(n=N, k=3, eps="1/8", extra=6, alpha="7/152", cos=roots,
                cosh=isolate(36, Q(1), Q(2), 20),
                rows=[list(range(1,10)), [18,15,13,11,10], [17,16,14,12]])


def atan_bounds(d):
    s = sum(Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(6))
    return s, s+Q(1, 13*d**13)


def gamma_upper():
    # Machin identity by the tangent addition law. The angles are
    # positive and in the principal quadrant.
    x = Q(1, 5)
    for _ in range(2):
        x = 2*x/(1-x*x)
    insist((x-Q(1,239))/(1+x/239) == 1, "angle")
    pi_lo = 16*atan_bounds(5)[0]-4*atan_bounds(239)[1]
    catalan_hi = sum(Q((-1)**j,(2*j+1)**2) for j in range(61))
    return 4*catalan_hi/pi_lo


def verify(proof):
    n = proof["n"]
    insist((n, proof["k"], proof["extra"]) == (N, 3, 6), "instance")
    eps, alpha = rational(proof["eps"]), rational(proof["alpha"])
    insist(eps == Q(1,8) and 0 < alpha <= eps and (1-eps+alpha)/alpha == 20, "multiplier")
    t = 3*n
    # q=n+5, u=15. P_30 <= 30 Gamma_1 + log(1+eps), since
    # 1+eps cosh(30v) <= (1+eps) exp(30v) on the positive half-line.
    e_lo = sum(Q(1, factorial(j)) for j in range(8))
    e_hi = e_lo + Q(9, 8*factorial(8))
    insist(e_hi**28 < t, "log t > 28")
    deficit = Q((2*n-5)*28, t-1) - eps/(2*(1-eps)) - 15*gamma_upper() - eps/2
    insist(deficit > 1, "strict obstruction")

    # q=n+6. Now use H=1-eps+alpha(1+T_36(c*x)), c=cos(pi/36).
    # H=1-eps at both endpoints. The object indexed by j has
    # z=cos(theta_j+i*h)/c, with cosh h the C below.
    q = n+6
    a, b = map(rational, proof["cosh"])
    insist(1 < a < b and cheb(36,a) < 20 < cheb(36,b), "hyperbolic root")
    roots = [tuple(map(rational, pair)) for pair in proof["cos"]]
    insist(len(roots) == 18, "all angles")
    c, C = roots[0]
    insist(c > 0, "positive compression")
    prev, ratios = Q(1), []
    for l, r in roots:
        insist(-1 < l < r < prev and l*r > 0 and cheb(18,l)*cheb(18,r)<0, "root order")
        prev = l
        x = [p*h/z for p in (l,r) for h in (a,b) for z in (c,C)]
        imag2_lo = (1-max(l*l,r*r))*(a*a-1)/(C*C)
        imag2_hi = (1-min(l*l,r*r))*(b*b-1)/(c*c)
        insist(imag2_lo > Q(1,200**2), "derivative bound per object")
        upper = max((v+1)**2 for v in x)+imag2_hi
        lower = (0 if min(x)<=1<=max(x) else min((v-1)**2 for v in x))+imag2_lo
        ratios.append(upper/lower)

    # B=t^(1/(t-1)) < 1+p and 0<beta<p. Then
    # B^q = t^(1/3) B^(6+1/3) < 12201.
    p = Q(1,10**9)
    insist(comb(t-1,5)*p**5>t and 12200**3>t and 12200*(1+p)**7 < 12201,
           "ordinary growth")
    rows = proof["rows"]
    insist(len(rows)==3 and sorted(i for row in rows for i in row)==list(range(1,19)), "coverage")
    total = 0
    bounds = []
    for j, row in enumerate(rows):
        count = q-len(row)-int(j==0)
        total += count
        slope = count/(1+p)-200*len(row)
        insist(slope > 0, "monotone on each side of the ordinary zero")
        value = 12201**2*prod(ratios[i-1] for i in row)
        if j == 0:
            # Maximize v exp(-slope*v)/2 for v=1+x >= 0.
            value /= (2*e_lo*slope)**2
        r = isqrt((10**12*value.numerator)//value.denominator)+1
        insist(value <= Q(r,10**6)**2 < 1, "left peak")
        bounds.append(Q(r,10**6))
    insist(total == 3*n-1, "multiplicity")
    return deficit, bounds


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--file", type=Path, default=FILE)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write:
        from poly import save
        data = generate()
        verify(data)
        save(args.file, data)
    gap, bounds = verify(load(args.file))
    print("At d=5, log(K/sqrt(1-eps)) >", int(gap*1000)/1000)
    print("At d=6, left peak ratios <=", [float(b) for b in bounds])
    print("First successful cap", N+6)
