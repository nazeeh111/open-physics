"""Exact scalar identities for the equal cycle, adjacent tie, and rectangle calculations."""
from sympy import symbols,factor,expand,Rational as F,Matrix
def zero(x): assert factor(x)==0,factor(x)
n,j,r,t,s,x,Y=symbols('n j r t s x Y')
for m,A,B,H in [(1+n,0,1,n**4+2*n**3-2*n**2+1),(3-n,1,0,n**4-6*n**3+14*n**2-24*n+21)]:
 c=(m-4)*(3*A+B)/(2*m*(m*m-4))+(-m*(A+B)+2*n*(A-B))/(m*(m*m-n*n))+(A+3*B)/(2*m*m)
 assert n not in factor(c/H).as_numer_denom()[0].free_symbols
q=j+1;k=-2-j
for p,H in [(j,2*q**3+8*q**2+8*q+3),(-j,7-6*j+10*j**2-2*j**3)]:
 m=3+p
 c=(-m+4*p-6*j)/(m*(m*m-j*j))-3*(m+2*k)/(m*(m*m-k*k))+2/(m*m)
 assert j not in factor(c/H).as_numer_denom()[0].free_symbols
A,B=(1-j)**-2,(1-k)**-2
c=-(4+2*j)*(A+3*B)/(4*(16-j*j))-(4+2*k)*(B+3*A)/(4*(16-k*k))+(2*(A+B)+4/((1-j)*(1-k)))/16
zero(c-6*(q**4+4*q*q+35)/((q*q-25)*(q*q-9)*(q*q-4)**2))
zero((1+x**-2)*(1-x)**2-(x+1/x)*(x+1/x-2))
zero((j/k+k/j)-2*(1+q*q)/(1-q*q))
zero((1+2*j)/(1-j*j)+(1+2*k)/(1-k*k)-6/((1-j)*(3+j)))
zero((x*Y-(2-r))**2+(1-r**2)*((1-x**2)*Y**2-1)
     -(1-r**2+r**2*x**2)*(Y-(2-r)*x/(1-r**2+r**2*x**2))**2
     -(1-r**2)*((2+2*(1-r)**2)*(1-x**2)-1)/(1-r**2+r**2*x**2))
zero(4+r**4+2*r**2-2*r*(2+r**2)-1-(1-r)*(3-r+r**2-r**3))
zero((4*(2-s)**2+8)*(1+s)-24-4*s*(1-s)*(2-s))
A=3*t/(t-s**2)
zero((4-4*t)*(2-A)+12*t/A-4*((t-1)*(t+2*s**2)+(t-s**2)**2)/(t-s**2))
zero((1+t**3+t**6)**3-(1+t**3)*(1+t**5)**3-(2*t**3-3*t**5+6*t**6-3*t**8+7*t**9-3*t**10+6*t**12-3*t**13+2*t**15))
zero(2/(s*(s+1))-1/(s*(s-1))-1/(s*(s+3))+8/(s*(s+1)*(s-1)*(s+3)))
print('Scalar coefficient identities passed')
