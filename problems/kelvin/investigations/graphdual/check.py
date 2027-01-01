"""Exact arithmetic for graphdual.tex. Run with Python 3.11+, assertions on."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def add(*polys):
    result = [F(0)] * max(map(len, polys))
    for p in polys:
        for i, x in enumerate(p):
            result[i] += x
    return result


def times(p, q):
    result = [F(0)] * (len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i+j] += a*b
    return result


def scale(p, a):
    return [F(x)*a for x in p]


def stretch(p, a):
    return [F(x)*a**i for i, x in enumerate(p)]


def poly_power(p, k):
    ans = [F(1)]
    for _ in range(k):
        ans = times(ans, p)
    return ans


def value(p, x):
    return sum(F(a)*x**i for i, a in enumerate(p))


def integral(p, a, b, j=0):
    return sum(F(c)*(F(b)**(i+j+1)-F(a)**(i+j+1))/(i+j+1)
               for i, c in enumerate(p))


def bernstein(p, a, b, level=0):
    # Compose with a+(b-a)u. Convert power coefficients to Bernstein.
    n = len(p)-1
    a, b = F(a), F(b)
    coeff = [sum(F(p[i])*comb(i,j)*a**(i-j) for i in range(j,n+1))*(b-a)**j
             for j in range(n+1)]
    be = [sum(coeff[j]*F(comb(i,j),comb(n,j)) for j in range(i+1))
          for i in range(n+1)]
    assert min(be[0], be[-1]) >= 0
    if min(be) >= 0:
        return 1
    assert level < 18
    mid = (a+b)/2
    return bernstein(p,a,mid,level+1)+bernstein(p,mid,b,level+1)


def partitions(word=(0,)):
    if len(word) == 7:
        yield word
        return
    for x in range(max(word)+2):
        yield from partitions(word+(x,))


def tests():
    cases = tri = 0
    def delta(a,b,c):
        return (a != b)+(b != c)-(a != c)
    for w in partitions():
        y, x, g = w[:3], w[3:6], w[-1]
        m = sum(delta(x[i-2],y[i],x[i-1]) for i in range(3))
        r = sum(delta(x[i],g,y[i]) for i in range(3))
        target = len(set(y)) == 3
        assert m+r >= target
        t = sum(F(1,2)*(int(y[0]==z) != int(y[1]==z))*(1-2*(y[2]==z))
                for z in set(w))
        assert t == target
        cases += 1
        tri += target
    assert (cases,tri) == (877,372)
    print("Seven-site partitions", cases, "tricolored", tri)


def kernel():
    mu = [0,F(1,2)]
    nu = times(mu,[1,6,-3])
    h1 = scale([0,8,6,-3],F(27,32))
    h2 = scale(times([16,-8,1],[-6,9]),F(9,32))
    sigma = [times(mu,stretch(h,3)) for h in (h1,h2)]
    assert integral(nu,0,2)==3 and integral(nu,0,2,1)==F(56,15)
    assert integral(sigma[0],0,F(2,3))+integral(sigma[1],F(2,3),F(4,3))==3
    # The radial density of the six long chords, on (0,2) and (2,4).
    long_chords = [add(scale(stretch(nu,F(1,2)),F(1,2)),
                       scale(stretch(sig,F(1,3)),F(1,3))) for sig in sigma]
    assert long_chords[1]==[0,-F(11,8),F(27,8),-F(21,16),F(9,64)]
    long_moments = [integral(long_chords[0],0,2,j)+integral(long_chords[1],2,4,j)
                    for j in [0,1,3]]
    assert long_moments == [6,F(419,30),F(717,7)]
    print("Long chord moments", *long_moments)
    c = F(64,25)
    inner = [0,0,F(201,500)]
    outer = long_chords[1]
    # The derivative of outer(z)/z^2 has the sign of z outer'(z)-2 outer(z).
    assert value(inner,c)>=value(outer,c)
    cases = bernstein(outer,c,4)
    cases += bernstein([(2-i)*a for i,a in enumerate(outer)],c,4)
    cut = [0,F(2,3),F(4,3),2,c,F(8,3),4]
    def sig(x):
        return sigma[0] if x<F(2,3) else sigma[1] if x<F(4,3) else [0]
    signed_moments = [0,0]
    for a,b in zip(cut,cut[1:]):
        z = (a+b)/2
        pos = add(mu if z<2 else [0], scale(nu,2) if z<2 else [0], sig(z),
                  scale(stretch(sig(z/2),F(1,2)),F(1,2)))
        kernel = add(pos,scale(long_chords[int(z>=2)],-1))
        envelope = inner if z<c else outer
        cases += bernstein(add(kernel,envelope),a,b)
        for j in [0,1]:
            signed_moments[j] += integral(kernel,a,b,j)
    assert signed_moments == [7,F(4,3)]
    root = [3,-3,1]
    # y=1/(1-r) in the positive Taylor remainder estimate.
    g = add(scale(poly_power(root,3),9*F(93,1000)**2),
            scale(times([0,1],times(poly_power([3,-1],2),poly_power([1,-1],3))),-1))
    cases += bernstein(g,0,1)
    print("Bernstein intervals",cases,"signed moments",*signed_moments)
    def mom(j):
        return integral(inner,0,c,j)+integral(outer,c,4,j)
    # Moments of the separation of two independent uniform unit ball points.
    ball = [0,0,3,-F(9,4),0,F(3,16)]
    assert [integral(ball,0,2,j) for j in (0,1,3)]==[1,F(36,35),F(32,21)]
    return 1+F(3,4)*mom(1),mom(3)/16


def sqrt_hi(x):
    d = 10**15
    a = isqrt(x.numerator*d*d//x.denominator)
    assert F(a,d)**2 <= x < F(a+1,d)**2
    return F(a+1,d)


def low(x,digits=12):
    return str(x*10**digits//1).zfill(digits+1)[:-digits]+'.'+str(x*10**digits//1).zfill(digits+1)[-digits:]


def constants():
    a, b = kernel()
    t, k = F(69,2000), F(21,1000)
    m = F(27,35)*t-F(2,21)*t**3
    d = F(9,16)*t
    def loss(u):
        x = F(7,4)*t*u-m/3
        return F(186,1000)*x*sqrt_hi(x)+(d*u)**2/3
    g = F(1544,10**5)
    assert loss(1)<=2*m/3-g
    assert loss(32)<=2*m/3-g+31*k
    assert g+32*d<=31*k and k>d
    A = a+k
    gap = F(835,10**6)
    assert g-b*t*t>A*gap
    def atan(q,terms):
        return sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(terms))
    pi_lo,pi_hi = 16*atan(5,10)-4*atan(239,11),16*atan(5,11)-4*atan(239,10)
    clo,chi = F(48359758,10**7), F(48359759,10**7)
    assert clo**3<36*pi_lo<36*pi_hi<chi**3
    assert clo*(1+gap)>F(484001,10**5)
    eta = chi/(t*A)
    assert chi*(1+4*m/(3*A))<5
    assert 6+F(531,20)*3/A<15
    assert 10+78*eta<1120
    print("A, B and certified relative gain rounded down",low(A),low(b),low((g-b*t*t)/A))
    print("Full perimeter lower bound rounded down",low(clo*(1+gap)))
    n = 2**15
    s,h = F(1,n*n),F(1,n**3)
    cert = (F(484001,10**5)-15*s)/(1+1120*s)
    sample = 1+h*h/(4*s*s)
    bound = (cert-6*sample*s)/(sample+3*(n+6)*h/4)
    assert bound > F(4840004,10**6)
    Rlo,Rhi = F(62,100),F(621,1000)
    assert Rlo*chi<3 and Rhi*clo>3 and Rlo*clo<3 and Rhi*chi>3
    root3 = F(1733,1000)
    assert root3**2 > 3
    assert 6*root3/Rlo+2*(root3/Rlo)**3/400<17
    u = F(8,25)
    assert 6*u+2*u**3<2
    assert Rlo*(u-F(1,4))>root3*h
    assert 3*t+root3*h/(2*Rlo)<F(1,4)
    assert 3*pi_hi*(Rhi+root3*h)**2<4
    assert F(11,100)+root3/20 < u*Rlo
    assert 3*t*Rhi+root3/40 < F(11,100)
    pair_upper = F(48376,10**4)
    assert chi+51*s**-1*h < pair_upper
    assert cert>F(4840004,10**6)
    discrepancy = (cert-pair_upper)*(1+1120*s)/(2*eta)
    assert discrepancy>F(1,12000)
    print("n=32768 graph lower bound",low(cert),"sampling endpoint",low(bound))
    print("Pair-coupled relaxation upper bound less than 4.8376")
    print("Mean triple discrepancy lower bound",low(discrepancy))


def patch():
    # h=1/20, L=4. Work in site coordinates on the periodic lift.
    # The orbit size is 80^3. Only nearby translated blocks can give a nonempty trace.
    def norm(p):
        return sum(x*x for x in p)
    grid = product(range(-16,17),repeat=3)
    block = set(sorted(grid,key=lambda p:(norm(p),p))[:8000])
    assert max(map(norm,block))<=13**2
    points = sorted(p for p in product(range(-2,3),repeat=3) if 25*norm(p)<=121)
    assert len(points)==33
    def cuts(sites):
        trace = Counter()
        for i,(x,y,z) in enumerate(sites):
            for a,b,c in block:
                trace[x-a,y-b,z-c] |= 1<<i
        assert all(abs(y)<=15 for x in trace for y in x)
        out = Counter()
        top = 2**len(sites)-1
        for mask in trace.values():
            if mask!=top:
                out[min(mask,top-mask)] += 1
        out[0] = 16000-sum(out.values())
        assert out[0]>=0
        return out
    law = cuts(points)
    assert sum(law.values())==16000
    intersections = {}
    for i,p in enumerate(points):
        for j,q in enumerate(points[:i]):
            difference = tuple(x-y for x,y in zip(p,q))
            num = sum(a for v,a in law.items() if ((v>>i)^(v>>j))&1)
            x,y,z = difference
            if difference not in intersections:
                intersections[difference] = sum((a+x,b+y,c+z) in block for a,b,c in block)
            assert num==2*(8000-intersections[difference])
    for select in [list(range(0,len(points),2)),list(range(1,len(points),3)),list(range(7))]:
        law2 = cuts([points[i] for i in select])
        small = Counter()
        top = 2**len(select)-1
        for mask,a in law.items():
            r = sum(((mask>>i)&1)<<j for j,i in enumerate(select))
            small[min(r,top-r)] += a
        assert small==law2
    print("Patch sites",len(points),"binary outcomes",len(law),
          "constant mass",F(law[0],16000),"pair checks",comb(len(points),2),"restrictions",3)


if __name__=="__main__":
    tests()
    constants()
    patch()
