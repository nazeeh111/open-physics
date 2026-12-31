"""Exact determinant discriminants for one-zero exceptional lines."""
import sympy as s
from itertools import combinations
m=(2,3,5,7)
edges=['13','14','23','24','34']
w=[m[int(i)-1]*m[int(j)-1]for i,j in edges]
z,t=s.symbols("z t")
def determinant(S):
    a,b,c,d,e=S
    x,y,h=a-c,b-d,a+b-e
    return s.expand(-b*x*x-a*y*y+h*x*y)
def disc(S):
    A,B,C,D=[s.expand(determinant(S)).coeff(z,j) for j in (3,2,1,0)]
    return s.expand(B**2*C**2-4*A*C**3-4*B**3*D-27*A*A*D*D+18*A*B*C*D)
def label(S):return ','.join(edges[i] for i in S)
for j in combinations(range(5),3):
    i,l,k=j
    r,v=[a for a in range(5)if a not in j]
    # x,y,u are weighted squares. Impose u=-x-y, x=1.
    S=[None]*5
    S[i]=z/w[i]
    S[l]=t*z/w[l]
    S[k]=-(1+t)*z/w[k]
    S[r]=s.Rational(1,w[r])
    S[v]=-s.Rational(1,w[v])
    # Squared reciprocal summands are w_i^3/(weighted square).
    A=w[i]**3*t*(-1-t)
    B=w[l]**3*(-1-t)
    C=w[k]**3*t
    H=(A-B-C)**2-4*B*C
    d=disc(S)
    res=s.resultant(H,d,t)
    assert s.degree(H,t)==4 and s.degree(d,t)<=6 and res!=0
for i in range(5):
    first,*other=[a for a in range(5)if a!=i]
    for k in other:
        a,b=first,k;c,d=[e for e in other if e!=k]
        S=[0]*5
        S[a]=w[a]**2*z;S[b]=w[b]**2*z;S[c]=s.Integer(w[c]**2);S[d]=s.Integer(w[d]**2)
        S[i]=-sum(w[k]*S[k] for k in range(5))/w[i]
        assert bool(disc(S)) == (not (i==4 and (a,b)==(0,1)))

W=-s.Rational(51,140)
H=[-s.Rational(3,20),s.Rational(7,20),s.Rational(3,20)]
V=-s.Rational(15,14)
assert W*V-(W+V-H[0])**2/4!=0
for j in (1,2):
    k=s.Rational(m[0],m[j])**2
    assert (1-k)*W-H[0]+k*H[j]!=0
print("PASS ten triple-pair eliminations, fifteen two-pair discriminants, three adjacent double-root tests.")
