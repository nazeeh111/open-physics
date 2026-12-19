"""Finite checks of the two-strip rate and the elliptic Fourier calculation."""
import cmath
import math
from fractions import Fraction as F

pi = math.pi
T = 3
M, N = 8, 4

def y(a):
    return math.asinh(math.sin(pi * a)) / pi

def optimum(v):
    return math.acos(v * math.sqrt(2 / (1 + v*v))) / pi

for v in (0., .05, .2, .75, .99, .9999, .999999):
    a = optimum(v)
    gain = y(a) - v*a
    assert gain > 0
    assert all(y(j/40000) - v*j/40000 <= gain + 3e-15 for j in range(20001))
    if 1-v < 2e-5:
        assert abs(gain/(1-v)**1.5 - 2/(3*pi)) < 2e-6

# Check the real-part cross condition directly on an off-centre rectangle.
count = 0
for ia in range(1,10):
    a = ia/20
    for ib in range(-ia+1,ia):
        b = ib/20
        for ic in range(32):
            c = ic/75
            s1 = cmath.log(cmath.tan(pi*(a+b+1j*c)/2))
            s2 = cmath.log(cmath.tan(pi*(a-b-1j*c)/2))
            bal = math.sin(pi*a)**2-math.sin(pi*b)**2-math.sinh(pi*c)**2
            assert abs(bal) > 1e-10
            assert (abs(s1.imag)+abs(s2.imag)<pi/2) == (bal>0)
            count += 1

# Independent exact arithmetic for the even part of the addition formula.
def cubic(z):
    return 4*(z-5)*(z+2)*(z+3)
a, g, h = F(-2), F(76), F(120)
for p in (F(21,4), F(-6), F(-11,4), F(1,3)):
    for q in (F(9), F(17,3), F(-7), F(-8,3)):
        assert cubic(p) == 4*p**3-g*p-h
        expr = (cubic(p)+cubic(q))/4-(p+q+a)*(p-q)**2
        assert expr == (q-a)*p**2+(q**2-g/4+2*a*q)*p-q*g/4-h/2-a*q**2

# Numerical probes only. Two independent integrations, one in the real
# midpoint parameters and one after moving through both imaginary poles.
c0 = -pi*pi/3 + 2*pi*pi*sum(math.sinh(pi*T*j)**(-2) for j in range(1,7))

def wp(z):
    return c0 + pi*pi*sum(cmath.sin(pi*(z+1j*j*T))**(-2) for j in range(-6,7))

def derivative(z):
    return -2*pi**3*sum(cmath.cos(pi*(z+1j*j*T))/cmath.sin(pi*(z+1j*j*T))**3
                         for j in range(-6,7))

root = wp(.5+.5j*T).real
def u(z):
    return wp(z)-root

assert wp(.5).real > root > wp(.5j*T).real
xu = [(j+.5)/128-.5 for j in range(128)]
times = [T*((j+.5)/192-.5) for j in range(192)]
ux = [u(x) for x in xu]
ut = [u(.5+1j*t) for t in times]
def transform(v,n):
    return sum(cmath.exp(-2j*pi*n*x)*a*v/(a+v) for x,a in zip(xu,ux))/len(xu)

def poles(x):
    lo, hi = 0., .45
    r = u(x).real
    assert (r+u(1j*hi)).real>0
    for _ in range(52):
        b = (lo+hi)/2
        if (r+u(1j*b)).real > 0:
            hi = b
        else:
            lo = b
    b = (lo+hi)/2
    assert 0 < b < x
    return b, -r*r/derivative(1j*b)

xx = [(j+.5)/354 for j in range(177)]
res = [poles(x) for x in xx]
err = 0.
tests = 0
for n in range(1,N+1):
    row = [transform(v,n) for v in ut]
    for m in range(1,min(M,T*n)+1):
        om = 2*pi*m/T
        direct = sum(cmath.exp(om*(.5+1j*t))*v for t,v in zip(times,row))/len(times)
        integ = sum(math.cos(2*pi*n*x)*2*(z*cmath.exp(1j*om*b)).real
                    for x,(b,z) in zip(xx,res))/len(xx)
        alt = 2*pi*integ/(T*(1-math.exp(-om)))
        err = max(err,abs(direct-alt))
        assert abs(direct-alt) < 1e-7
        assert direct.real > 0 and alt > 0
        tests += 1
print("cross tests",count,"; exact polynomial tests",16)
print("sampled elliptic Fourier coefficients",tests,"; two numerical integrals agree to 1e-7")
print("Finite diagnostics only. No asymptotic sign, lattice limit or mass bound follows.")
