"""Independent numerical identities for the slit and averaged cusp argument."""
from cmath import sqrt as csqrt, atan as catan
from math import pi, sin, cos, atan, sqrt, log, exp, isclose, tanh, atanh

a = 2 / pi


def value(z):
    w = csqrt(z*z-a*a)
    return (z-w+a*catan(w/a)).real


def kernel(rho, y):
    return log(abs((abs(y)+rho)/(abs(y)-rho)))/(pi*pi*abs(y))


def average(rho, y):
    steps = 40000
    return sum(rho*sin(t)/(y*y-2*y*rho*cos(t)+rho*rho)
               for t in ((i+.5)*pi/steps for i in range(steps)))/(pi*steps)


for j in range(1,100):
    r = j*a/100
    assert isclose(value(r+1e-10j),r,abs_tol=2e-8)
    eps = 1e-7
    der = (value(r+eps*1j)-r)/eps
    assert isclose(der,sqrt(a*a-r*r)/r,rel_tol=2e-7,abs_tol=2e-7)
for j in range(1,121):
    r = 1+j/8
    assert value(r) <= 1-2/(pi*pi*r)+1e-14
    assert 0 < value(r) <= 1
    assert abs(value(r)-value(complex(r,0))) < 1e-14
    assert abs((1-value(r))*r-2/pi**2) < .02/(r*r)
for x in (.01,.03,.1,.4,1.,2.,100.):
    for y in (.1,.5,1.,3.,30.):
        assert 0 < value(x+y*1j) < 1
        assert isclose(value(x+y*1j),value(x-y*1j),abs_tol=1e-12)

comparisons = 0
for rho in (.001,.01,.063):
    for f in (.02,.5,.75,1.25,1.5,3.,15.):
        y = rho*f
        assert isclose(kernel(rho,y),average(rho,y),rel_tol=1e-8)
        assert isclose(kernel(rho,-y),average(rho,-y),rel_tol=1e-8)
        comparisons += 2

# Under y=d exp(-w), the coefficient of G(w) in the rescaled convolution
# is exactly R(v-w). Its two tails decay with exponent 2.
d = .2
for j in range(-100,101):
    if not j:
        continue
    t = j/10
    v,w = max(t,0)+1,max(-t,0)+1
    rho,y = d*exp(-v),d*exp(-w)
    r = exp(t)*atanh(exp(-abs(t)))
    assert isclose(kernel(rho,y)*pi*pi*y*y/(2*rho),r,rel_tol=1e-9)
    rest = r - int(t>0)
    assert rest > 0
    if abs(t)>1:
        assert rest < 2*exp(-2*abs(t))
print("slit slopes 99, ray losses 120, half-plane samples 35,",
      "Poisson comparisons", comparisons, "and 200 convolution identities")
