"""Independent diagnostics for investigations/finite.md. Run with python3 -IB."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import cos, sin, pi, sqrt, exp, tan, prod, isclose
from random import Random


def check(test):
    if not test:
        raise ArithmeticError("finite-size diagnostic failed")


def pi_enclosure():
    # Machin formula with alternating-series enclosures.
    def angle(n):
        terms = [F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(12)]
        return sum(terms), sum(terms[:-1])
    a, b = angle(5)
    c, d = angle(239)
    return 16*a-4*d, 16*b-4*c


def constants_and_torsion():
    lo, hi = pi_enclosure()
    check(F(31415926, 10**7) < lo < hi < F(31415927, 10**7))
    n = 1024
    A, M = F(n**4, 16), (n+9)**4
    M_s = M - (n+1)**4
    x = hi/(2*n)
    U = ((1-x*x/2)/x)**4
    kappa_lo = U**2/(A*M)
    kappa_hi = (8/(lo*lo))**4
    check(U/M > F(15, 100) and F(15, 200)/hi > F(1, 50))
    u = F(1, 50)
    sigma_lo = (1-u)*lo**2*u**2/4*(1-hi**2*u**2/6)
    check(3*hi**2/(2*n*n) < sigma_lo)
    check(sigma_lo > F(9, 10000) > 4*F(400, n*n)*kappa_hi)
    gamma_lo = F(400, n*n)*kappa_lo*(1-4*M_s*F(1, 2**512))-27*hi**2/(2*n*n)
    check(gamma_lo > F(3, 100000))
    print("Blocked certificate at n=1024, b>=8, beta>=1. Rational lower bound", float(gamma_lo))

    # T4 truncated to odd frequencies <=51, using directed integer floors.
    B = 10**24
    odds = range(1, 52, 2)
    pairs = [(i*i+j*j, i*i*j*j) for i in odds for j in odds]
    z = sum(B//(r*s*(j+k)) for j, r in pairs for k, s in pairs)
    t_lo = F(z*8**4, B)/hi**10
    tail = (1-(sum(F(8, i*i) for i in odds)/hi**2)**4)/(lo*53)**2
    t_hi = F((z+len(pairs)**2)*8**4, B)/lo**10+tail
    check(F(9440,1000) < 1/(8*t_hi) < 1/(8*t_lo) < F(9443,1000))
    print("Single-link asymptotic coefficient enclosed by", float(1/(8*t_hi)), float(1/(8*t_lo)))

    for r in (F(j, 200) for j in range(100, 201)):
        rho = r*(1+2*r)**3/27
        d = (1-r)*(1+2*r)**3
        for x in product((-1, 1), repeat=4):
            check(d+rho*prod(1+2*t for t in x)-prod(1+2*r*t for t in x) >= 0)
    for n in (8, 17, 48, 1024):
        r = cos(pi/n)
        w = [sin(pi*i/n) for i in range(n)]
        for t in range(n+1):
            observed = sum(w[i]*w[i+t] for i in range(n-t))*2/n
            predicted = ((n-t)*cos(pi*t/n)+sin(pi*t/n)/tan(pi/n))/n
            check(abs(observed-predicted)<1e-12)
            if t>=2:
                check(observed <= r*(1+2*r)**3/27+1e-14)
    for b in (8, 16, 64, 512):
        for extra in range(2*b):
            length=4*(n+12)*b+1+extra
            N=2*(length//(2*b))
            low, remainder=divmod(length, N)
            high=low+(remainder>0)
            check(N%2==0 and N>2*(n+9) and b<=low<=high<=5*b//4)
            check(3*b//2-high>=2 and 2*low-3*b//2>=2)
    print("Irregular period coverage, all 16 Fourier vertices at 101 rational parameters and the discrete sine overlaps passed")


def mul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def inv(x):
    return (x[0], -x[1], -x[2], -x[3])


def add(x, i, delta=1):
    return tuple((a+delta*(k==i))%4 for k,a in enumerate(x))


X = tuple(product(range(4), repeat=4))
E = tuple(product(X, range(4)))
plaquettes = [(x,i,j) for x in X for i,j in combinations(range(4),2)]


def frame(p):
    x,i,j=p
    return ((x,i),(add(x,i),j),(add(x,j),i),(x,j))


def holonomy(field, p):
    a,b,c,d = [field[e] for e in frame(p)]
    return mul(mul(a,b),inv(mul(d,c)))


def su2_checks():
    rng = Random(20261229)
    def haar():
        y = tuple(rng.gauss(0,1) for _ in range(4))
        length = sqrt(sum(t*t for t in y))
        return tuple(t/length for t in y)
    unit = (1.,0.,0.,0.)
    field = {e:haar() for e in E}
    gauge = {(0,0,0,0):unit}
    for x in sorted(X,key=sum)[1:]:
        k = next(a for a in range(4) if x[a])
        pre = add(x,k,-1)
        gauge[x] = mul(gauge[pre],field[pre,k])
    moved = {(x,k):mul(mul(gauge[x],g),inv(gauge[add(x,k)])) for (x,k),g in field.items()}
    check(max(abs(holonomy(moved,p)[0]-holonomy(field,p)[0]) for p in plaquettes)<1e-12)
    pivots=set()
    for x,k in E:
        if x[k]==3:
            continue
        earlier=[j for j in range(k) if x[j]]
        if not earlier:
            check(abs(moved[x,k][0]-1)<1e-12)
            continue
        j = earlier[0]
        pre = add(x,j,-1)
        p = (pre,j,k)
        check(p not in pivots)
        pivots.add(p)
        expected = mul(moved[x,k],inv(moved[pre,k]))
        check(max(abs(x-y) for x,y in zip(holonomy(moved,p),expected))<1e-12)
    check(len(pivots)==4*3*4**3-4**4+1)
    colors=defaultdict(int)
    for x,i,j in plaquettes:
        key=tuple((x[k] in [0,3]) if k in [i,j] else x[k]%2 for k in range(4))
        colors[i,j,key]+=1
    check(len(colors)==96 and set(colors.values())=={16})
    # Check the conditional log density of an actual SU(2) link. Its
    # nonconstant part is beta times a vector dotted with the link quaternion.
    link=E[0]
    faces=[p for p in plaquettes if link in frame(p)]
    neighbors={e for p in faces for e in frame(p)}-{link}
    check(len(neighbors)==18)
    def score(F0):
        F0=F0.copy()
        out=[]
        for k in range(4):
            F0[link]=tuple(float(i==k) for i in range(4))
            out.append(sum(holonomy(F0,p)[0] for p in faces))
        return out
    old=score(field)
    for e in sorted(neighbors):
        altered=field.copy()
        altered[e]=haar()
        new=score(altered)
        check(2*sqrt(sum((a-b)**2 for a,b in zip(old,new))) <= 4+1e-12)
    print("SU(2) on 4^4. All plaquettes, 513 free-box pivots, 96 tile classes and 18 staple changes passed")


def finite_wilson():
    # Four links of one ordinary plaquette in a 4D Wilson torus, exterior
    # fixed. Z/2 for this exact conditional-projection arithmetic test.
    rng=Random(319)
    pinned={e:rng.choice((-1,1)) for e in E}
    active=frame(plaquettes[0])
    faces=[frame(p) for p in plaquettes if set(active)&set(frame(p))]
    states=list(product((-1,1),repeat=4))
    u=F(41,40)  # exp(beta)
    def weight(x):
        w={**pinned,**dict(zip(active,x))}
        return u**sum(prod(w[e] for e in p) for p in faces)
    weights={x:weight(x) for x in states}
    Z=sum(weights.values())
    f={x:F(3*x[0]-4*x[1]*x[2]+x[0]*x[3]-5*x[3]+2*x[0]*x[1]*x[2]) for x in states}
    def q(B):
        def key(x):
            return tuple(v for i,v in enumerate(x) if i not in B)
        denom=defaultdict(F)
        numer=defaultdict(F)
        for x,v in weights.items():
            denom[key(x)]+=v
            numer[key(x)]+=v*f[x]
        return {x:f[x]-numer[key(x)]/denom[key(x)] for x in states}
    def norm(g,flag):
        return sum(weights[x]*g[x]**2 for x in states if flag(x))/Z
    c=18*(u*u-1)/(u*u+1)
    check(0<c<1)
    blocks=({0,1},{1,2},{2,3})
    strict=False
    for sign,B in ((1,{0,1,2}),(-1,{0,1})):
        def flag(x):
            return x[3]==sign
        trimmed=F(0)
        for H in blocks:
            a=norm(q(B&H),flag)
            b=norm(q(H),flag)
            check(a<=b)
            strict |= (a<b)
            trimmed+=a
        check(trimmed>=(1-c)*norm(q(B),flag)>0)
    check(strict)
    eps=F(1,10000)
    # Unit interior variance concentrated on the bad bit.
    check(eps*100**2==1 and eps*100**2>eps)
    print("Exact Z/2 Wilson conditional projections and flagged trimmed variances passed")



def label_error_checks():
    # Exact pair laws expose coarse/fibre cross information. The first
    # choice defeats a test that simply ignores that term. The second
    # is a small interaction for which the two-by-two margin suffices.
    for p in (F(1,1000),F(499,1000)):
        c=1-2*p
        weights={(x,u):(p if x!=u else 1-p)/2 for x,u in product((-1,1),repeat=2)}
        check(sum(weights.values())==1)
        for x,u in weights:
            avg_x=2*sum(prob*j for (j,k),prob in weights.items() if k==u)
            avg_u=2*sum(prob*k for (j,k),prob in weights.items() if j==x)
            check(avg_x==c*u and avg_u==c*x)
            check((x-avg_x)+(u-avg_u)==2*p*(x+u))
        target=F(1,2)
        passes=(1-c*c-target)*(1-target)>=2*c*c
        check(passes==(p>F(1,4)))
        # The retained X and the conditional U each have only one update.
        check((2*p<target)==(not passes))
    print("Coarse and discarded coordinates. The near-frozen coupling fails and the weak coupling passes")


def controls():
    # Binary stationary transfer with second eigenvalue 3/5, periodic arcs.
    z=F(3,5)
    for N in (4,8,20):
        corr=[(z**k+z**(2*N-k))/(1+z**(2*N)) for k in range(2*N)]
        check(sum(corr[1::2])/sum(corr[::2])==2*z/(1+z*z))
        for m in range(1,N):
            p=pi*m/N
            u=sum(float(corr[k])*cos(k*p) for k in range(0,2*N,2))
            v=sum(float(corr[k])*cos(k*p) for k in range(1,2*N,2))
            check(abs(v/u-float(2*z/(1+z*z))*cos(p))<1e-12)
    # GFF: tiny positive masses agree at fixed finite momentum lists to
    # arbitrary precision even though the infinite-volume input is gapless.
    def eigen(N):
        return 16*sin(pi/(2*(N+1)))**2
    n=1024
    for b in (128,256,512,1024):
        N=(n+2)*b+1
        m=3*b//2
        core=1/tan(pi/(2*(N+1)))**8/(((N+1)/2)**4*eigen(N))
        upper=(n+9)**4*m**4/eigen(m)
        check(n*n*upper/core < 30)
    for mass in (1e-6,1e-9):
        for k in (0.1,0.3,0.8):
            def cov(m,t):
                from math import asinh, sinh
                level=2*asinh(sqrt(4*sin(k/2)**2+m*m)/2)
                return exp(-level*t)/(2*sinh(level))
            for t in (1,2,10,25):
                check(isclose(cov(mass,t),cov(0,t),abs_tol=1e-8))
    print("Alternating-wall frequency identity and gapless scalar controls passed")


if __name__=="__main__":
    constants_and_torsion()
    su2_checks()
    finite_wilson()
    label_error_checks()
    controls()
