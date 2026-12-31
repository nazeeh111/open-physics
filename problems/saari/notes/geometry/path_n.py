# Exact test for the pole of the path vector field at N=0.
import sympy as s
x,y,t,g=s.symbols("x y t g")
M=y*x**3+(1-y)*g*(1-x)**3
N=y*x**2-(1-y)*g*(1-x)**2
H=-y*(1-y)*M/2
L=y*x**3/H+2/y
def D(a):return a.diff(y)+t*a.diff(x)
K=(2*L-D(H)/H)/4
B=-4*M/3*(K*(K-L)-D(K))
for X in [s.Rational(2,3),s.Integer(2)]:
    a={x:X,y:2,g:-8}
    assert N.subs(a)==0
    b=s.factor(B.subs(a));v=s.factor(D(N).subs(a))
    nums=[s.resultant(b,b.diff(t)-j*v,t)for j in range(4)]+[s.resultant(b,v,t)]
    assert s.degree(b,t)==2 and all(nums)
    print(X,b,v,nums)
