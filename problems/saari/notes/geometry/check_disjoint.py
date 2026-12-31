"""A double crossing zero with nonzero A, B, X, Y, R in equation (11).

Normalize the logarithmic derivative of the second oscillator to one.
The list F is the Taylor expansion of (s/(S2*time**2))**(-3/2).
T is the force combination a*T_A+b*T_B with leading pole order four.
All Laurent coefficients in the final comparison are multiplied by S2**(3/2).
"""
import sympy as s
t=s.symbols('t')
a=-4*t*(1+2*t)/3
b=-4*(2+t)/3
def mul(A,B,i):
    return s.factor(sum(A[j]*B[i-j] for j in range(i+1)))
def osc(l,r):
    p=[1,r]
    for j in range(2,7):p.append(s.factor(-l*p[-2]/(j*(j-1))))
    return p
A=osc(a,-t);B=osc(b,1)
x=[t*q for q in A];y=B
r=[-(1+t)*mul(A,B,i)for i in range(7)]
S=[s.factor(2*(x[i]+y[i]+r[i]))for i in range(7)]
def dd(Z):
    return [(j+1)*v for j,v in enumerate(Z[1:])]
L=[s.factor((a+b)*S[i]/2-a*B[i]-b*t*A[i])for i in range(7)]
Z=[s.factor(a*(t*dd(A)[i]-(1+t)*mul(dd(A),B,i))+b*(dd(B)[i]-(1+t)*mul(A,dd(B),i)))for i in range(5)]
F=[s.Integer(1)]
for i in range(1,5):
    F.append(s.factor(sum((-s.Rational(3*j,2)-(i-j))*S[j+2]*F[i-j] for j in range(1,i+1))/(S[2]*i)))
T=[s.factor(-2*(i-3)*mul(L,F,i)-(4*mul(Z,F,i-1) if i else 0)) for i in range(5)]
sumT=[s.factor(-2*(i-3)*mul(r,F,i)-(3*S[2] if i==2 else 0)) for i in range(4)]
out=[]
for j in range(5):
    lhs=[-240,0,-12*(a+b),0,-2*a*b][j]*S[2]
    rhs=(j-4)*(j-5)*T[j]+(a*b*sumT[j-2] if j>=2 else 0)
    out.append(s.factor(lhs-rhs))
assert S[:3]==[0,0,-2*t*(t+1)]
assert out[:2]==[0,0]
assert s.cancel(out[2]-8*t*(t+1)*(85*t**2-8*t+85)/9)==0
assert s.cancel(out[3]-32*t*(t-1)*(t+1)*(13*t**2+136*t+13)/81)==0
assert s.gcd(s.together(out[2]).as_numer_denom()[0], s.together(out[3]).as_numer_denom()[0]).as_poly(t).monic().as_expr()==t**2+t
print("PASS double crossing zero, incompatible coefficients of orders -4 and -3")
