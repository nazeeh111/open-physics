"""Independent Gaussian-layer certificate using radial variation and hitting times."""
from argparse import ArgumentParser
from bisect import bisect
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from io import StringIO
from math import factorial, isqrt
from pathlib import Path
from subprocess import run
from os import close
from tempfile import mkstemp

if not __debug__:
    raise SystemExit("Enable assertions")

HERE = Path(__file__).resolve().parent
SCRATCH = HERE.parents[1] / ".scratch" / "layercheck"
SOURCE = HERE.parent / "transportclock" / "allocation.txt"
DIGEST = "e3dcbcc080d782e477e92ff437b2ea15bbbd8636f195867df94482af6fc98861"
FREE_DIGEST = "6e4f104a84a2736579e71cc859846e931905611a4965b2712b7fc77df447c84c"
FREE_VARIATION = F(61402, 1000)
N, M, T, R = 50, 7, 22, 3
SIGMA = F(8, 25)
K, Z = 4096, 4096
S = 1 << 56
H = 1 << 140
BASE = 1 << 350


def ceil(a,b):
    return -((-a)//b)


def atan_inverse(n):
    a = sum(F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(192))
    return a, a+F(1,385*n**385)


pl, pu = atan_inverse(2)
ql, qu = atan_inverse(3)
PI = 4*(pl+ql)
PI_UPPER = 4*(pu+qu)
assert F("3.14") < PI < PI_UPPER < F("3.15")
C0 = isqrt(BASE**2//(2*PI_UPPER))
C1 = 1+isqrt(BASE**2//(2*PI))


@cache
def center(k):
    """Lower Taylor coefficients for the density and CDF about k/16."""
    assert 0 <= k <= 13*16
    # First evaluate both at the center with extra precision for cancellation.
    a = b = BASE
    g = h = u = v = 0
    for j in range(401):
        left, right = (a,b) if j%2 == 0 else (-b,-a)
        g += left
        h += right
        u += left//(2*j+1)
        v += ceil(right,2*j+1)
        den = 512*(j+1)
        a = a*k*k//den
        b = ceil(b*k*k,den)
    g -= b
    u -= ceil(b,803)
    assert g > 0 and u > 0
    p = g*C0//BASE
    q = ceil(h*C1,BASE)
    assert 0 < p <= q
    low = H//2 + (u*C0*k*H)//(16*BASE**2)
    high = H//2 + ceil(v*C1*k*H,16*BASE**2)
    assert 0 <= high-low <= 2
    # a_j is the normalized jth derivative of phi at k/16.
    # Its numerator below has denominator 16^j j!, before the factor phi.
    density, cdf = [], [low]
    prev, val, den = 0, 1, 1
    for j in range(41):
        lower = min(p*val,q*val)*H//(den*BASE)
        upper = ceil(max(p*val,q*val)*H,den*BASE)
        assert 0 <= upper-lower <= 2
        density.append(lower)
        cdf.append(lower//(j+1))
        prev, val = val, -k*val-256*j*prev
        den *= 16*(j+1)
    return density, cdf


def gauss(x):
    """Approximate H*phi and H*Phi, each to at most eight integer units."""
    k, residue = divmod(16*x.numerator,x.denominator)
    den = 16*x.denominator
    a,b = center(k)
    p = q = 0
    for c in reversed(a):
        p = c + (p*residue)//den
    for c in reversed(b):
        q = c + (q*residue)//den
    return p,q


def tail(x):
    """H times four upper-tail moments of orders 1,3,4,5, within 2^20."""
    a,b = x.numerator,x.denominator
    assert 0 <= a <= 13*b
    p,q = gauss(x)
    t,u = a*a,b*b
    return (p,
            (t+2*u)*p//u,
            3*(H-q) + (t+3*u)*a*p//(u*b),
            (t*t+4*t*u+8*u*u)*p//(u*u))


def quantiles():
    # A dyadic lower bracket, verified by two independent endpoint signs.
    grid = 1 << 80
    result = []
    for i in range(1,N):
        l,h = 0,8*grid
        def residual(x):
            return 3*(N-i)*H - 2*N*tail(F(x,grid))[2]
        while h-l > 1:
            mid = (l+h)//2
            if residual(mid) < 0:
                l = mid
            else:
                h = mid
        assert residual(l) < -2*N*(1<<20)
        assert residual(h) > 2*N*(1<<20)
        result.append(F(l,grid))
    assert result == sorted(set(result))
    return result


def layers(j, cuts, values):
    """N successive Gaussian mass bands, integrated as overlaps of solid balls."""
    v = 25*(2*j+1)
    d,u = 50*K,16*K     # r=v/d, sigma=u/d
    assert F(u,d)==SIGMA
    left, right = F(abs(d-v),u), F(d+v,u)
    a,b = tail(left),tail(right)
    c1 = (v-d)**3*(v+3*d)
    c3 = 6*(d*d-v*v)*u*u
    c4 = 8*v*u**3
    c5 = -3*u**4
    den = 24*v*u**3
    assert abs(c1)+abs(c3)+abs(c4)+abs(c5) < den*(1<<24)
    def partial(w):
        return (c1*w[0]+c3*w[1]+c4*w[2]+c5*w[3])//den
    def inner(w):
        return H-2*w[2]//3 if v<d else 0
    def beyond(w):
        return 2*d**3*w[0]//(3*u**3)
    base = inner(a)+partial(a)
    full = base-partial(b)+beyond(b)
    i0,i1 = bisect(cuts,left),bisect(cuts,right)
    cumul = ([0] + [inner(m) for m in values[:i0]]
             + [base-partial(m) for m in values[i0:i1]]
             + [full-beyond(m) for m in values[i1:]] + [full])
    assert len(cumul) == N+1
    out = []
    for x,y in zip(cumul,cumul[1:]):
        v0 = (N*(y-x)*S)//H
        assert -1 <= v0 <= S
        out.append(max(0,v0))
    return out


def odd_lower(a,b):
    """Lower integer approximation to 2 H atanh(a/b)."""
    assert 0 <= 3*a <= b
    x = H*a//b
    y = x*x//H
    p = 0
    for k in range(99,0,-2):
        p = H//k + p*y//H
    return 2*p*x//H


LOG_TWO = odd_lower(1,3)


def level(z):
    # Use the upper bound on Phi in the decreasing function -log.
    _,q = gauss(abs(z))
    p = (H-q if z<0 else q)+8
    assert 0 < p < H
    n = H.bit_length()-p.bit_length()
    if (p<<n)>H:
        n -= 1
    x = p<<n
    assert H//2 <= x <= H
    return (n*LOG_TWO+odd_lower(H-x,H+x))*S//H


def width(k):
    # log(k/(k-1)) = 2 atanh(1/(2k-1)).
    m = 2*k-1
    w = sum(F(2,(2*j+1)*m**(2*j+1)) for j in range(24)) + F(3,m**49)
    return ceil(w*S,1)


def exponent_tables():
    # Four base-8192 digits, argument unit 2^-44.
    base = H-(H>>44)+(H>>89)
    for _ in range(4):
        v = H
        row = []
        for _ in range(8192):
            row.append(ceil(v*S,H))
            v = ceil(v*base,H)
        base = v
        yield row


def allocation(free=False):
    data = (SOURCE.with_name("free.txt") if free else SOURCE).read_bytes()
    assert sha256(data).hexdigest() == (FREE_DIGEST if free else DIGEST)
    rows = [list(map(int,line.split())) for line in data.splitlines()]
    assert len(rows)==N and all(len(r)==N for r in rows)
    assert all(min(r)>0 and sum(r)==10**9 for r in rows)
    assert all(sum(c)==10**9 for c in zip(*rows)) == (not free)
    return rows


def prepare(free=False):
    rows = allocation(free)
    cuts = quantiles()
    values = [tail(x) for x in cuts]
    if free:
        # Weighted third moments control the inverse-radius average.
        # Each endpoint error is at most 2^20 + H*512/2^80 < 2^70.
        moments = [tail(F(0))[1], *(m[1] for m in values), 0]
        upper = sum(sum(col)*(u-v+(1<<71))
                    for col,u,v in zip(zip(*rows),moments,moments[1:]))
        theta = F(upper,H*10**9)
        assert M*(4+2*theta/SIGMA) < FREE_VARIATION
        print("weighted third moment below",ceil(theta*10**12,1),"times 10^-12",flush=True)
    stream = StringIO()
    def line(values):
        stream.write(" ".join(map(str,values))+"\n")
    line([K*R,Z])
    line(level(F(2*i+1,2*Z)) for i in range(M*Z-1,-M*Z-1,-1))
    for row in exponent_tables():
        line(row)
    line(width(k) for k in range(N,1,-1))
    for row in rows:
        line(row)
    for j in range(R*K):
        line(layers(j,cuts,values))
    return stream.getvalue()


def exp_upper(x):
    return 1/sum(F(x)**j/factorial(j) for j in range(66))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--free", action="store_true",
                        help="use free.txt and report only the unnormalized score numerator")
    free = parser.parse_args().free
    assert (N,M,R,T,S,H)==(50,7,3,22,1<<56,1<<140)
    assert M**2 > 2*T and (R-1)/SIGMA > 6
    assert N*T*exp_upper(18) < F(1,2)
    assert F(2,1)/PI < F(4,5)**2
    # Integral variation bound M(4+2 sqrt(2/pi)/sigma) < 63.
    assert M*(4+2*F(4,5)/SIGMA)==63
    penalty_r = (FREE_VARIATION if free else F(63))/(8*K*K)
    penalty_z = F(R**3,3*Z**2)
    penalty_t = F(T*T+2*T+2,3)*exp_upper(T)
    print("matrix SHA-256", FREE_DIGEST if free else DIGEST, flush=True)
    payload = prepare(free)
    kind = "row-stochastic" if free else "doubly stochastic"
    print("positive",kind,"allocation, 49 quantile brackets checked",flush=True)
    print("radial midpoints",R*K,"score thresholds",2*M*Z,flush=True)
    SCRATCH.mkdir(exist_ok=True,parents=True)
    fd, file_name = mkstemp(dir=SCRATCH, prefix="race-")
    program = Path(file_name)
    try:
        close(fd)
        run(["c++","-std=c++17","-O3","-Wall","-Wextra",str(HERE/"race.cpp"),
             "-o",str(program)],check=True)
        command = [str(program)] + (["--free"] if free else [])
        num = int(run(command,input=payload,text=True,stdout=-1,check=True).stdout)
    finally:
        program.unlink(missing_ok=True)
    midpoint = F(num,4*K**3*S)
    assert midpoint > 0
    lower = midpoint-penalty_r-penalty_z-penalty_t
    scale = 10**12
    print("node sum numerator",num)
    print("radial, score, time losses at most, times 10^12",
          *(ceil(p*scale,1) for p in (penalty_r,penalty_z,penalty_t)))
    print("integral lower bound times 10^12",lower*scale//1)
    power = 8*(36*PI)**2*(lower/SIGMA)**6
    a,b = 0,10*scale
    assert lower > 0 and power < 10**6
    while b-a>1:
        m=(a+b)//2
        if F(m,scale)**6 < power:
            a=m
        else:
            b=m
    assert F(a,scale)**6 < power
    if free:
        assert a>=5_305_181_159_430
        print("unnormalized score numerator >",f"{a//scale}.{a%scale:012d}")
    else:
        assert a>=5_178_816_464_223
        print("full perimeter lower bound >",f"{a//scale}.{a%scale:012d}")


if __name__ == "__main__":
    main()
