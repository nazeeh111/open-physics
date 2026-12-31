"""Algebraic identity checks for pair-sums.md, curve-rank.md and curve-single.md.
Run here with Python, SymPy 1.14 and the command python3 -B check_lower.py.
This is a symbolic calculation, not a proof of the geometry or analytic steps.
"""
from sympy import Matrix, symbols, eye, diag, zeros, cancel, expand, factor, diff, simplify
def zero(x):
    if hasattr(x, "rows"):
        for entry in x: zero(entry)
    else:
        value=cancel(expand(x))
        assert value==0, value
m1,m2,m3,m4=symbols("m1 m2 m3 m4",positive=True)
a,b,c=symbols("a b c",positive=True)
x,y,s=symbols("x y s")
M=m1+m2+m3+m4
v=Matrix([m2,m3,m4])
T=diag(m2,m3,m4)-v*v.T/M
D=diag(a,b,c)
L=m1*D+D*v*Matrix([[1,1,1]])
zero(L*T-m1*D*diag(m2,m3,m4))
H=Matrix([[3*(x+y),x,y],[x,3*(x+s),s],[y,s,3*(y+s)]])
zero(H.det()-24*(x+y+s)*(x*y+x*s+y*s)+16*x*y*s)
# Double eigenvalue and simple eigenvalue of an equal-weight star.
z=symbols("z")
zero((z*eye(3)-L.subs({a:1,b:1,c:1})).det()-(z-m1)**2*(z-M))
print("PASS star force metric, slope determinant, equal-coefficient spectrum.")

# Cross-product anticommutator and spectral ratio.
def cross(x):
    a,b,c=x
    return Matrix([[0,-c,b],[c,0,-a],[-b,a,0]])
t=Matrix([x,y,s]); S=cross(t)
V=Matrix(3,3,symbols("z0:9")); Z=V+V.T
zero(S*Z+Z*S-cross(Z.trace()*t-Z*t))
g,h=symbols("g h")
d=lambda w:(w-h)*(w-(1+g)*h)
zero(d((2+g)*h)-d(0))
zero(d(-(2+g)*h)/d(0)-9-2*g*g/(1+g))
X,Y,T1,T2=symbols("X Y T1 T2")
zero(Y*(X+Y)*(T1**2-4)+X*(X+Y)*(T2**2-4)-X*Y*(T1-T2)**2-
     ((Y*T1+X*T2)**2-4*(X+Y)**2))
# Matching cubic.
A,B,P,Q,N,R=symbols("A B P Q N R",positive=True)
T1,T2=2+Q*z,2+P*z
L=N/z
left=L**2-A*T1*L+A**2+P*(T1**2-4)
right=L**2+B*T2*L+B**2+Q*(T2**2-4)
zero(z*(left-right)-(P*Q*(Q-P)*z**3+(A**2-B**2-(A*Q+B*P)*N)*z-2*(A+B)*N))
# The discriminant of u^3 - m u - n is 4m^3-27n^2.
r,a,b,q=symbols("r a b q",positive=True)
A=2*a*q;B=2*b*q;P=q**2*r**2;Q=q**2
D=Q-P
N=(A+B)*R/D
l=R-1+r**2
m=1+(R-1)*r**2
u=((A*Q+B*P)*N-(A**2-B**2))/(P*Q*D)
v=2*(A+B)*N/(P*Q*D)
# Cancel a positive factor before expanding.
scaled=4*(cancel(u*q**4*r**2*(1-r**2)**2))**3-27*(cancel(v*q**6*r**2*(1-r**2)**2))**2*r**2*(1-r**2)**2
zero(scaled-64*(a+b)**3*(4*(l*a+m*b)**3-27*R**2*r**2*(1-r**2)**2*(a+b)))
zero(l*r+m-(1+r)*((1-r)**2+R*r))
zero(4*(x+y)**3-27*x*y**2-(2*x-y)**2*(x+4*y))
print("PASS axis identity, resonance, midpoint equation, matching cubic and discriminant.")

# Single bounded pair. Norm-square angular momentum and local binary signs.
m=m1+m2
alpha=m2/m; beta=m1/m; mu=m1*m2/m; rho=mu/m
K=diag(m3,m4)-Matrix([m3,m4])*Matrix([[m3,m4]])/M
J=Matrix([[0,s],[-s,0]])
zero((K*J*K*J).trace()+2*K.det()*s**2)
for e1 in (-1,1):
    for e2 in (-1,1):
        a=m3*(m1*e1+m2*e2)
        d=m3*(m1*alpha**2*e1+m2*beta**2*e2)
        zero(d-mu*m3*(alpha*e1+beta*e2))
        zero(d-e1*e2*rho*a)
A,B,C,k=symbols("A B C k")
a1=k*(B+C);a2=-k*(A+C);a3=k*(A+B)
zero(X*Y*(Y-X)*(a1/X+a2/Y+a3/(Y-X))-k*(A*X**2+B*Y**2+C*(Y-X)**2))
zero(M*mu-m1*m2-rho*(m*m3+m*m4))
# Physical example with widely unequal mass scale.
for m1,m2,m3,m4 in [(1,1,1,1),(1,2,3,4),(1,10**18,10**9,7),(10**17,1,1,1)]:
    m=m1+m2;w=m1*m2; A=m*m3;B=m*m4;C=m3*m4
    total=m+m3+m4
    assert (w+A+B+C)**3*m**2 - w**3*m*total > w**3*(A+B+C)
print("PASS normal-line signs, angular momentum skew term, potential cancellation, Jensen factors.")
