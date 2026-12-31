"""Rational checks for the constants and finite inequalities in the paper."""
from fractions import Fraction as Q
from math import factorial, prod


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def exp_bounds(x):
    require(0 <= x <= 8, x)
    n = 90
    lo = sum(x**j / factorial(j) for j in range(n))
    hi = lo + (x**n / factorial(n)) / (1 - x / (n + 1))
    return lo, hi


E0, E1 = Q(2718, 1000), Q(2719, 1000)
c = Q(7, 25)
e0, e1 = exp_bounds(Q(1))
require(E0 < e0 < e1 < E1, 'e')
require(c * exp_bounds(1+c)[0] > 1, 'omega')
r = 1/c - 1
require(r**14 > E1**13 and r**10 > E1**9, 'large m')
require(7 > 2*E1**2*c, 'Y shift m=5')
require(2*(1-c) > E1*c, 'interior m=1')
require(4*c < Q(24,100)*exp_bounds(2-c)[0], 'cubic numerator')
inv = (Q(1,4) + Q(8,21)*exp_bounds(Q(1,2))[1] +
       Q(1,6)*exp_bounds(Q(2))[1] + Q(1,28)*exp_bounds(Q(4))[1])
require(Q(24,100) * inv < 1, 'cubic norm')
print('Exponential, power, and cubic inequalities verified.')


def small_test(m, p, tau):
    n = m + p
    f = m + p//2
    lhs = Q(n, 2)**n
    rhs = c**(p//2) * f**f * E1**(p//2 + tau) * exp_bounds(c)[1]
    require(lhs > rhs, (m, p, tau))
    print('Small t', (m, p, tau), 'lower ratio', float(lhs / rhs))


for triple in [(1, 4, 0), (3, 6, 1), (5, 6, 1)]:
    small_test(*triple)

n = 29
require((Q(n,2)/E1)**n > c**13 * (2*n)**16, 'm=3 p=26')

# Certify a convenient rational lower bound on Y for each move.
checks = []
for m, p in [(3, j) for j in range(2, 26, 2)] + [(5, 2), (5, 4)]:
    n = m + p
    rhs = (n/(2*E1))**n / c**m
    a, b = 1, 10_000
    while a + 1 < b:
        mid = (a+b)//2
        if Q(mid, 100)**p < rhs:
            a = mid
        else:
            b = mid
    y = Q(a,100)
    require(y > 1 and y**p < rhs, (m, p, y))
    ratio = r**m * (1-1/y)**p * (1/E1 if p <= 4 else E0)
    require(ratio > 1, (m, p, y, ratio))
    checks.append((m,p,y,ratio))
for m,p,y,ratio in checks:
    print(f'Move {m=:d} {p=:2d}  Y>{float(y):5.2f}  ratio >= {float(ratio):.8f}')
print('All 14 moves verified. The smallest ratio exceeds 1.12.')
require(min(t[3] for t in checks)>Q(112,100),'rounded minimum')

# End constants. F(A,L) increases in A and decreases in L on these brackets.
W0,W1=Q('.27846454276107379'),Q('.27846454276107380')
require(W0*exp_bounds(1+W0)[1]<1<W1*exp_bounds(1+W1)[0],'singleton')
L0,L1=Q('1.19967864025773383391'),Q('1.19967864025773383392')
A0,A1=Q('.81002735209794775085'),Q('.81002735209794775088')
require((L0-1)*exp_bounds(2*L0)[1]<L0+1,'lambda lower')
require((L1-1)*exp_bounds(2*L1)[0]>L1+1,'lambda upper')
require((A0*A0+1-L0*L0)*exp_bounds(1+A0+L0)[1]<2*(L0+1),'alpha lower')
require((A1*A1+1-L1*L1)*exp_bounds(1+A1+L1)[0]>2*(L1+1),'alpha upper')
J0,J1=A0*A0+1-L1*L1,A1*A1+1-L0*L0
require(Q('.21691547')<J0<J1<Q('.21691548'),'J')
require((A1-Q(1,5))**2<L0**2-1 and (1-A0)**2<L0**2-1,'quadratic roots')
require(Q('2.67997070')**2<2/W1<2/W0<Q('2.67997071')**2,'two and three sites')
require(Q('3.68343057')**2<8/(e1*J1)<8/(e0*J0)<Q('3.68343058')**2,'four sites')
require(27*e1*J1<16,'strict gap')
print('Certified the displayed leading constants.')

# Two locations of odd multiplicity on one side.
K=Q(27,4)
for u,small,large in ((Q(1,2),Q(7,8),Q(1)),(Q(3,8),Q(23,31),Q(7,8))):
    gx=1-u-u/(K*small)
    gy=u-(1-u)*large/K
    require(K*gx*gy>1 and gx>0 and gy>0,'interpolation')
    require(gx**8*(K*small)**int(8*u)>1,'first factor')
    require(gy**8*(K/large)**int(8*(1-u))>1,'second factor')
c=Q(13,25)
require((4/(2*E1))**2>c and (8/(2*E1))**2>c*E1,'base estimates')
require(28/(2*E1)>5 and 6>2*E1,'large powers')
for p in range(5,25,2):
    require(((p+3)/(2*E1))**(p+3)>c**3*5**(p-3),('large distance',p))
require((5/c-1)**3>exp_bounds(1+2*E1)[1],'shift by one')
require(4*W0>Q('1.1') and Q('2.9')**4>exp_bounds(Q(4))[1],'endpoint')
require(c/Q('1.1')<Q('0.48'),'small radius')
require(c*exp_bounds(Q('.48'))[1]*4/E0**2<Q('.46'),'quartic upper')
f=Q(8,3)
require((Q(3)/E1)**18>c**5*exp_bounds(Q('1.44'))[1]*(f/E0)**8,'degree six')
nodes=list(map(Q,('0','0.30','1.27','3.10','6.68')))
inv=sum(exp_bounds(x)[1]/prod(abs(x-y) for y in nodes if y!=x) for x in nodes)
require(Q('0.49')*inv<1,'quartic interpolation')
require(Q(25,13)*256/(27*E0)<K,'second endpoint')
require(4/(exp_bounds(Q('1.3'))[0]*J0)<Q('5.1'),'small quadratic radius')
require(4/(E0*Q('.49'))<Q('5.1'),'large quadratic radius')
require(Q('5.1')/(3*W0)<K and 5*W0>1,'second endpoint with three or more copies')
print('Verified the bounds for two nonempty lists.')

# Second-order expansion. After clearing the numerical denominators,
# all identities below have degree at most three in each of alpha and J.
# The affine perturbation identity also has degree at most four in t.
# Interpolation on the displayed grids therefore suffices.
for alpha in map(Q,range(4)):
    for J in map(Q,range(4)):
        s=2*(1+alpha)
        p=2*alpha+J
        h=2*alpha**2-3*alpha-J
        for t in map(Q,range(5)):
            left = h*t + J*(3-alpha)
            M = t*(t*t-s*t+p)
            right = ((t*t-2*alpha*t+J)*(3-alpha-(5*t-t*t)/2)
                     -(t-3)*M/2)
            require(left==right,'affine perturbation')
        m2=4+2*alpha
        m3=s*m2-2*p
        m4=s*m3-p*m2
        moment = (11*m2/8-m3/3-(25*m2-10*m3+m4)/8+(3-alpha)**2/2)
        shift = (9*s-6*(s*s-2*p)+s**3-3*s*p)/8
        f2=moment+shift
        require(12*f2==2*alpha**2-17*alpha+37-J,'left coefficient')
        g2=Q(17,12)-alpha/2-alpha**2/2+J/4+h/2
        k2=Q(34,3)-2*alpha-alpha**2+J/2+h
        final=(-Q(35,8)-(4-alpha)/2+k2-g2-f2)/2
        require(48*final==11-26*alpha+8*alpha**2-4*J,'expansion')
print('Verified the polynomial identities for the second-order term.')
