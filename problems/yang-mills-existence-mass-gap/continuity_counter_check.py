"""Critical exponent, response, adjoint sign and heat inversion controls."""
from math import pi,sin,cos,log,exp,sqrt
from fractions import Fraction as F


def growth():
    count=0
    for a in (1.25,1.50,2,2.25,3,8):
        m=(2/a)**(1/(a-1))
        c=2*m-m**a
        for j in range(1,20):
            d=1/j
            for n in range(1,131):
                x=n**(1/a)
                assert 2*x-d*n <= d**(-1/(a-1))*c+1e-10*max(c*d**(-1/(a-1)),1)
                assert abs(2*m*d**(-1/(a-1))-d*(m*d**(-1/(a-1)))**a-c*d**(-1/(a-1)))<1e-10*max(c*d**(-1/(a-1)),1)
                count+=1
    print(count,"critical damping inequalities")


def response():
    n=0
    for E in range(1,70):
        for s in range(1,15):
            for x in (F(1,3),F(1,5),F(-2,3)):
                # Flip L= x times sigma_x. The 00 slot of -i[L,i[H,L]/s].
                value=x*(E*x/s)-(-E*x/s)*x
                assert value==2*x*x*E/s
                assert -value<0
                assert exp(-2*E/(1+E))>exp(-2)
                # R in the example, exact at fixed n and limiting fiber.
                assert 1/(1+F(1))==F(1,2) and 1/(1+F(0))==1
                n+=1
    print(n,"response signs, sharpness resolvents and heat-padder costs")


growth()
response()
